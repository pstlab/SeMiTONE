#![doc = include_str!("../README.md")]

//! # API overview
//! [`SeMiTONE`] owns the SAT and theory state. Build constraints with the types
//! in [`ast`], add them with [`SeMiTONE::assert`], then call
//! [`SeMiTONE::propagate`] to process queued assignments and detect theory
//! conflicts. `assert` can report a syntactic/SAT-level conflict immediately,
//! but `Ok(())` only means the constraint was accepted; it does not
//! establish that the current theory state is feasible. Applications can manage
//! search themselves with [`SeMiTONE::decide`] and [`SeMiTONE::cancel_until`],
//! or enable the optional `solver` feature for the built-in search loop.

mod arith_router;
pub mod ast;
mod dl_theory;
mod enum_theory;
mod euf_theory;
mod lra_theory;
#[cfg(feature = "parser")]
pub mod parser;
mod profiling;
mod proxy;
pub mod rational;
mod sat_solver;
#[cfg(feature = "solver")]
pub mod solver;
use crate::{
    arith_router::{ArithRouter, IneqFlags, RouteResult},
    ast::{ArithExpr, BoolExpr, EnumExpr, EufExpr, Expr},
    dl_theory::{DlTheory, ShortestPaths},
    enum_theory::EnumTheory,
    euf_theory::EufTheory,
    lra_theory::{ArithVar, LraTheory, SparseRow, tighten_int_bound},
    profiling::{SmtProf, TheoryKind},
    proxy::{ProxyRegistry, TheoryConstraint},
    rational::{InfRational, Rational},
    sat_solver::{Conflict, SatSolver},
};
pub use dl_theory::DlVar;
pub use euf_theory::FuncId;
pub use profiling::{SmtStats, TimingStats};
use rug::Assign;
use rustc_hash::{FxHashMap, FxHashSet};
pub use sat_solver::{BoolVar, Lit};
use tracing::trace;

/// Main solver entry point for propositional and theory constraints.
///
/// The solver combines a SAT core with propagation for linear real and integer
/// arithmetic, difference logic, finite-domain enums, and equality with
/// uninterpreted functions.
pub struct SeMiTONE {
    registry: ProxyRegistry,
    sat_solver: SatSolver,
    router: ArithRouter,
    lra_theory: LraTheory,
    enum_theory: EnumTheory,
    dl_theory: DlTheory,
    euf_theory: EufTheory,
    notified_len: usize,
    prof: SmtProf,
}

impl Default for SeMiTONE {
    fn default() -> Self {
        Self::new()
    }
}

impl SeMiTONE {
    /// Creates a new empty solver instance.
    pub fn new() -> Self {
        Self {
            registry: ProxyRegistry::new(),
            sat_solver: SatSolver::new(),
            router: ArithRouter::new(),
            lra_theory: LraTheory::new(),
            enum_theory: EnumTheory::new(),
            dl_theory: DlTheory::new(),
            euf_theory: EufTheory::new(),
            notified_len: 0,
            prof: SmtProf::default(),
        }
    }

    /// Allocates a new SAT literal.
    pub fn new_lit(&mut self) -> Lit {
        Lit::new(self.sat_solver.mk_var(), false)
    }

    /// Allocates a new Boolean variable.
    pub fn new_bool(&mut self) -> BoolExpr {
        BoolExpr::Var(self.sat_solver.mk_var())
    }

    /// Allocates a new integer variable.
    pub fn new_int(&mut self) -> ArithExpr {
        ArithExpr::IntVar(self.lra_theory.mk_int())
    }

    /// Allocates a new real variable.
    pub fn new_real(&mut self) -> ArithExpr {
        ArithExpr::RealVar(self.lra_theory.mk_real())
    }

    /// Allocates a new enum variable with the given finite domain.
    pub fn new_enum(&mut self, domain: impl IntoIterator<Item = usize>) -> EnumExpr {
        let domain_set: FxHashSet<usize> = domain.into_iter().collect();
        let var = self.enum_theory.mk_var(domain_set.clone());

        let lits: Vec<Lit> = domain_set.into_iter().map(|val| self.get_or_create_proxy(TheoryConstraint::EnumEq(var, val))).collect();

        if !lits.is_empty() {
            // At-least-one value in the domain must hold (unit-propagates immediately if len == 1)
            let _ = self.sat_solver.add_clause(lits.iter().copied());

            // At-most-one value in the domain can hold
            for i in 0..lits.len() {
                for j in (i + 1)..lits.len() {
                    let _ = self.sat_solver.add_clause([!lits[i], !lits[j]]);
                }
            }
        }

        EnumExpr::Var(var)
    }

    /// Allocates a new difference logic variable.
    pub fn new_dl_var(&mut self) -> DlVar {
        self.dl_theory.mk_var()
    }

    /// Allocates a new EUF variable.
    pub fn new_euf_var(&mut self) -> EufExpr {
        EufExpr::Var(self.euf_theory.new_var())
    }

    /// Allocates a new uninterpreted function symbol.
    pub fn new_euf_func(&mut self) -> FuncId {
        self.euf_theory.new_func_id()
    }

    /// Allocates a new EUF function application with the given function ID and arguments.
    pub fn new_euf_app(&mut self, func_id: FuncId, args: Vec<Expr>) -> EufExpr {
        let mut internal_args = Vec::with_capacity(args.len());
        for arg in &args {
            if let Expr::Euf(euf_arg) = arg {
                internal_args.push(euf_arg.node());
            } else {
                panic!("EUF application arguments must be EUF expressions, but got: {:?}", arg);
            }
        }

        let node_id = self.euf_theory.new_app(func_id, internal_args);
        EufExpr::App(node_id, func_id, args)
    }

    /// Returns the current number of SAT variables allocated in the solver core.
    ///
    /// This includes user-visible Boolean variables and internal proxy variables
    /// introduced while encoding compound constraints.
    pub fn num_vars(&self) -> usize {
        self.sat_solver.num_vars()
    }

    /// Adds a clause to the SAT core.
    ///
    /// Returns `Ok(())` when accepted, or `Err(Conflict)` when the clause
    /// is inconsistent at the current scope or requires a structural backtrack.
    pub fn add_clause(&mut self, clause: impl IntoIterator<Item = Lit>) -> Result<(), Conflict> {
        let t = SmtProf::start();
        let res = self.sat_solver.add_clause(clause);
        self.prof.stop_add_clause(t);
        res
    }

    /// Adds a learnt clause to the SAT core.
    ///
    /// Learnt clauses are typically generated by the solver during conflict analysis and
    /// are not part of the original problem. This method allows adding such clauses to the solver.
    ///
    /// Returns `Ok(())` when accepted, or `Err(Conflict)` when the clause
    /// is inconsistent at the current scope or requires a structural backtrack.
    pub fn add_learnt_clause(&mut self, clause: impl IntoIterator<Item = Lit>) -> Result<(), Conflict> {
        let t = SmtProf::start();
        let res = self.sat_solver.add_learnt_clause(clause);
        self.prof.stop_add_clause(t);
        res
    }

    /// Adds multiple clauses. Stops at the first conflict.
    pub fn add_clauses(&mut self, clauses: impl IntoIterator<Item = Vec<Lit>>) -> Result<(), Conflict> {
        for clause in clauses {
            self.sat_solver.add_clause(clause)?;
        }
        Ok(())
    }

    /// Adds a Boolean constraint to the current solver context.
    ///
    /// Returns `Ok(())` if accepted, or `Err((backtrack_level, clause))` if it
    /// immediately conflicts with the current assignment. Acceptance does not
    /// imply theory feasibility; call [`SeMiTONE::propagate`] to process queued
    /// literals and detect theory conflicts.
    pub fn assert(&mut self, expr: impl AsRef<BoolExpr>) -> Result<(), Conflict> {
        let mut prefix = Vec::new();
        self.assert_guarded(&mut prefix, expr.as_ref(), true)
    }

    /// Adds a guarded implication `guard => expr` directly as clauses without
    /// introducing Tseitin proxies for top-level connectives or equalities.
    ///
    /// Returns:
    /// - `Ok(false)` if `guard` is already falsified (either prior to this call
    ///   or immediately by level-0 / unit propagation during encoding),
    /// - `Ok(true)` if `guard` remains open (call [`SeMiTONE::propagate`] or
    ///   [`SeMiTONE::probe_implied`] for full theory consistency),
    /// - `Err(conflict)` if clause addition triggers a conflict or requires backtracking.
    pub fn assert_implies(&mut self, guard: Lit, expr: impl AsRef<BoolExpr>) -> Result<bool, Conflict> {
        match self.get_lit_val_and_level(guard) {
            Some((false, 0)) => return Ok(false),
            Some((true, 0)) => {
                let mut prefix = Vec::new();
                self.assert_guarded(&mut prefix, expr.as_ref(), true)?;
            }
            _ => {
                let mut prefix = vec![!guard];
                self.assert_guarded(&mut prefix, expr.as_ref(), true)?;
            }
        }
        Ok(self.get_lit_val(guard) != Some(false))
    }

    #[inline]
    fn prefix_satisfied_at_level0(&self, prefix: &[Lit]) -> bool {
        prefix.iter().any(|&l| self.get_lit_val_and_level(l) == Some((true, 0)))
    }

    /// Pushes `!lit` for each conjunct of `expr` (under `polarity`) into `prefix`.
    /// Returns `Ok(false)` if any conjunct is already false at level 0.
    fn push_negated_conjunction(&mut self, expr: &BoolExpr, polarity: bool, prefix: &mut Vec<Lit>) -> Result<bool, Conflict> {
        match (expr, polarity) {
            (BoolExpr::Not(inner), _) => self.push_negated_conjunction(inner, !polarity, prefix),
            (BoolExpr::True, true) | (BoolExpr::False, false) => Ok(true),
            (BoolExpr::False, true) | (BoolExpr::True, false) => Ok(false),
            (BoolExpr::And(args), true) | (BoolExpr::Or(args), false) => {
                for arg in args {
                    if !self.push_negated_conjunction(arg, polarity, prefix)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => {
                let lit = self.encode_bool(expr)?;
                let g = if polarity { lit } else { !lit };
                match self.get_lit_val_and_level(g) {
                    Some((false, 0)) => Ok(false),
                    Some((true, 0)) => Ok(true),
                    _ => {
                        prefix.push(!g);
                        Ok(true)
                    }
                }
            }
        }
    }

    fn assert_guarded(&mut self, prefix: &mut Vec<Lit>, expr: &BoolExpr, polarity: bool) -> Result<(), Conflict> {
        if self.prefix_satisfied_at_level0(prefix) {
            return Ok(());
        }

        match (expr, polarity) {
            (BoolExpr::Not(inner), _) => self.assert_guarded(prefix, inner, !polarity),
            (BoolExpr::True, true) | (BoolExpr::False, false) => Ok(()),
            (BoolExpr::False, true) | (BoolExpr::True, false) => self.add_clause(prefix.iter().copied()),
            (BoolExpr::Implies(lhs, rhs), true) => {
                let saved = prefix.len();
                let res = if self.push_negated_conjunction(lhs, true, prefix)? { self.assert_guarded(prefix, rhs, true) } else { Ok(()) };
                prefix.truncate(saved);
                res
            }
            (BoolExpr::Implies(lhs, rhs), false) => {
                self.assert_guarded(prefix, lhs, true)?;
                self.assert_guarded(prefix, rhs, false)
            }
            (BoolExpr::And(args), true) | (BoolExpr::Or(args), false) => {
                for arg in args {
                    self.assert_guarded(prefix, arg, polarity)?;
                    if self.prefix_satisfied_at_level0(prefix) {
                        break;
                    }
                }
                Ok(())
            }
            (BoolExpr::Or(args), true) | (BoolExpr::And(args), false) => {
                let mut clause = Vec::with_capacity(prefix.len() + args.len());
                clause.extend_from_slice(prefix);
                for arg in args {
                    let lit = self.encode_bool(arg)?;
                    let target_lit = if polarity { lit } else { !lit };
                    if self.get_lit_val_and_level(target_lit) == Some((true, 0)) {
                        return Ok(());
                    }
                    clause.push(target_lit);
                }
                self.add_clause(clause)
            }
            (BoolExpr::Eq(e1, e2), true) => self.assert_guarded_eq(prefix, e1, e2),
            (BoolExpr::Eq(e1, e2), false) => self.assert_guarded_neq(prefix, e1, e2),
            (BoolExpr::DlEq(from, to, b), true) => {
                let le_lit = self.mk_dl_le(*from, *to, b.clone(), false);
                let ge_lit = self.mk_dl_ge(*from, *to, b.clone(), false);
                self.add_clause(prefix.iter().copied().chain([le_lit]))?;
                self.add_clause(prefix.iter().copied().chain([ge_lit]))
            }
            (BoolExpr::DlEq(from, to, b), false) => {
                let le_lit = self.mk_dl_le(*from, *to, b.clone(), false);
                let ge_lit = self.mk_dl_ge(*from, *to, b.clone(), false);
                self.add_clause(prefix.iter().copied().chain([!le_lit, !ge_lit]))
            }
            (BoolExpr::Lt(e1, e2), true) | (BoolExpr::Ge(e1, e2), false) => {
                let lit = self.mk_le(e1, e2, true);
                self.add_clause(prefix.iter().copied().chain([lit]))
            }
            (BoolExpr::Le(e1, e2), true) | (BoolExpr::Gt(e1, e2), false) => {
                let lit = self.mk_le(e1, e2, false);
                self.add_clause(prefix.iter().copied().chain([lit]))
            }
            (BoolExpr::Ge(e1, e2), true) | (BoolExpr::Lt(e1, e2), false) => {
                let lit = self.mk_ge(e1, e2, false);
                self.add_clause(prefix.iter().copied().chain([lit]))
            }
            (BoolExpr::Gt(e1, e2), true) | (BoolExpr::Le(e1, e2), false) => {
                let lit = self.mk_ge(e1, e2, true);
                self.add_clause(prefix.iter().copied().chain([lit]))
            }
            _ => {
                let lit = self.encode_bool(expr)?;
                let target_lit = if polarity { lit } else { !lit };
                self.add_clause(prefix.iter().copied().chain([target_lit]))
            }
        }
    }

    fn assert_guarded_eq(&mut self, prefix: &[Lit], expr1: &Expr, expr2: &Expr) -> Result<(), Conflict> {
        match (expr1, expr2) {
            (Expr::Arith(a1), Expr::Arith(a2)) => {
                if a1 == a2 {
                    return Ok(());
                }
                let le_lit = self.mk_le(a1, a2, false);
                self.add_clause(prefix.iter().copied().chain([le_lit]))?;
                if self.prefix_satisfied_at_level0(prefix) {
                    return Ok(());
                }
                let ge_lit = self.mk_ge(a1, a2, false);
                self.add_clause(prefix.iter().copied().chain([ge_lit]))
            }
            (Expr::Bool(b1), Expr::Bool(b2)) => {
                let l1 = self.encode_bool(b1)?;
                let l2 = self.encode_bool(b2)?;
                if l1 == l2 {
                    return Ok(());
                }
                if l1 == !l2 {
                    return self.add_clause(prefix.iter().copied());
                }
                self.add_clause(prefix.iter().copied().chain([!l1, l2]))?;
                self.add_clause(prefix.iter().copied().chain([l1, !l2]))
            }
            (Expr::Enum(e1), Expr::Enum(e2)) => self.assert_guarded_enum_eq(prefix, e1, e2),
            (Expr::Euf(u1), Expr::Euf(u2)) => {
                let (id1, id2) = (u1.node(), u2.node());
                if id1 == id2 {
                    return Ok(());
                }
                let (min_id, max_id) = if id1 < id2 { (id1, id2) } else { (id2, id1) };
                let lit = self.get_or_create_proxy(TheoryConstraint::EufEq(min_id, max_id));
                self.add_clause(prefix.iter().copied().chain([lit]))
            }
            _ => panic!("Type mismatch in Eq: cannot compare different domains.\nLeft: {:?}\nRight: {:?}", expr1, expr2),
        }
    }

    fn assert_guarded_neq(&mut self, prefix: &[Lit], expr1: &Expr, expr2: &Expr) -> Result<(), Conflict> {
        match (expr1, expr2) {
            (Expr::Arith(a1), Expr::Arith(a2)) => {
                if a1 == a2 {
                    return self.add_clause(prefix.iter().copied());
                }
                let le_lit = self.mk_le(a1, a2, false);
                let ge_lit = self.mk_ge(a1, a2, false);
                self.add_clause(prefix.iter().copied().chain([!le_lit, !ge_lit]))
            }
            (Expr::Bool(b1), Expr::Bool(b2)) => {
                let l1 = self.encode_bool(b1)?;
                let l2 = self.encode_bool(b2)?;
                if l1 == l2 {
                    return self.add_clause(prefix.iter().copied());
                }
                if l1 == !l2 {
                    return Ok(());
                }
                self.add_clause(prefix.iter().copied().chain([l1, l2]))?;
                self.add_clause(prefix.iter().copied().chain([!l1, !l2]))
            }
            (Expr::Enum(e1), Expr::Enum(e2)) => match (e1, e2) {
                (EnumExpr::Const(c1), EnumExpr::Const(c2)) => {
                    if c1 == c2 {
                        self.add_clause(prefix.iter().copied())
                    } else {
                        Ok(())
                    }
                }
                (EnumExpr::Var(v), EnumExpr::Const(c)) | (EnumExpr::Const(c), EnumExpr::Var(v)) => {
                    if !self.enum_theory.initial_domain(*v).contains(c) {
                        return Ok(());
                    }
                    let p = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v, *c));
                    self.add_clause(prefix.iter().copied().chain([!p]))
                }
                (EnumExpr::Var(v1), EnumExpr::Var(v2)) => {
                    if v1 == v2 {
                        return self.add_clause(prefix.iter().copied());
                    }
                    let mut common: Vec<usize> = self.enum_theory.initial_domain(*v1).intersection(self.enum_theory.initial_domain(*v2)).copied().collect();
                    common.sort_unstable();
                    for val in common {
                        let p1 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v1, val));
                        let p2 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v2, val));
                        self.add_clause(prefix.iter().copied().chain([!p1, !p2]))?;
                    }
                    Ok(())
                }
            },
            (Expr::Euf(u1), Expr::Euf(u2)) => {
                let (id1, id2) = (u1.node(), u2.node());
                if id1 == id2 {
                    return self.add_clause(prefix.iter().copied());
                }
                let (min_id, max_id) = if id1 < id2 { (id1, id2) } else { (id2, id1) };
                let lit = self.get_or_create_proxy(TheoryConstraint::EufEq(min_id, max_id));
                self.add_clause(prefix.iter().copied().chain([!lit]))
            }
            _ => panic!("Type mismatch in Eq: cannot compare different domains.\nLeft: {:?}\nRight: {:?}", expr1, expr2),
        }
    }

    fn assert_guarded_enum_eq(&mut self, prefix: &[Lit], e1: &EnumExpr, e2: &EnumExpr) -> Result<(), Conflict> {
        match (e1, e2) {
            (EnumExpr::Const(c1), EnumExpr::Const(c2)) => {
                if c1 == c2 {
                    Ok(())
                } else {
                    self.add_clause(prefix.iter().copied())
                }
            }
            (EnumExpr::Var(v), EnumExpr::Const(c)) | (EnumExpr::Const(c), EnumExpr::Var(v)) => {
                if !prefix.is_empty() && !self.enum_theory.initial_domain(*v).contains(c) {
                    return self.add_clause(prefix.iter().copied());
                }
                let p = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v, *c));
                self.add_clause(prefix.iter().copied().chain([p]))
            }
            (EnumExpr::Var(v1), EnumExpr::Var(v2)) => {
                if v1 == v2 {
                    return Ok(());
                }

                let mut d1: Vec<usize> = self.enum_theory.initial_domain(*v1).iter().copied().collect();
                let mut d2: Vec<usize> = self.enum_theory.initial_domain(*v2).iter().copied().collect();
                d1.sort_unstable();
                d2.sort_unstable();

                // Fast path when either variable is already pinned at level 0.
                let pinned1 = d1.iter().copied().find(|&val| {
                    let p1 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v1, val));
                    self.get_lit_val_and_level(p1) == Some((true, 0))
                });
                let pinned2 = d2.iter().copied().find(|&val| {
                    let p2 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v2, val));
                    self.get_lit_val_and_level(p2) == Some((true, 0))
                });
                match (pinned1, pinned2) {
                    (Some(c1), Some(c2)) => {
                        return if c1 == c2 { Ok(()) } else { self.add_clause(prefix.iter().copied()) };
                    }
                    (Some(c1), None) => {
                        return if d2.binary_search(&c1).is_ok() {
                            let p2 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v2, c1));
                            self.add_clause(prefix.iter().copied().chain([p2]))
                        } else {
                            self.add_clause(prefix.iter().copied())
                        };
                    }
                    (None, Some(c2)) => {
                        return if d1.binary_search(&c2).is_ok() {
                            let p1 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v1, c2));
                            self.add_clause(prefix.iter().copied().chain([p1]))
                        } else {
                            self.add_clause(prefix.iter().copied())
                        };
                    }
                    (None, None) => {}
                }

                // Collect values in the intersection that are still alive at level 0.
                let mut alive_common = Vec::new();
                let (mut i, mut j) = (0, 0);
                while i < d1.len() && j < d2.len() {
                    match d1[i].cmp(&d2[j]) {
                        std::cmp::Ordering::Less => i += 1,
                        std::cmp::Ordering::Greater => j += 1,
                        std::cmp::Ordering::Equal => {
                            let val = d1[i];
                            let p1 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v1, val));
                            let p2 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v2, val));
                            if self.get_lit_val_and_level(p1) != Some((false, 0)) && self.get_lit_val_and_level(p2) != Some((false, 0)) {
                                alive_common.push((p1, p2));
                            }
                            i += 1;
                            j += 1;
                        }
                    }
                }

                match alive_common.len() {
                    0 => return self.add_clause(prefix.iter().copied()),
                    1 => {
                        let (p1, p2) = alive_common[0];
                        self.add_clause(prefix.iter().copied().chain([p1]))?;
                        return self.add_clause(prefix.iter().copied().chain([p2]));
                    }
                    _ => {}
                }

                // Direct arc-consistency encoding over d1 ∪ d2 with zero auxiliary variables.
                let (mut i, mut j) = (0, 0);
                while i < d1.len() || j < d2.len() {
                    if i < d1.len() && (j == d2.len() || d1[i] < d2[j]) {
                        let p1 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v1, d1[i]));
                        self.add_clause(prefix.iter().copied().chain([!p1]))?;
                        i += 1;
                    } else if j < d2.len() && (i == d1.len() || d2[j] < d1[i]) {
                        let p2 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v2, d2[j]));
                        self.add_clause(prefix.iter().copied().chain([!p2]))?;
                        j += 1;
                    } else {
                        let p1 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v1, d1[i]));
                        let p2 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v2, d2[j]));
                        self.add_clause(prefix.iter().copied().chain([!p1, p2]))?;
                        self.add_clause(prefix.iter().copied().chain([p1, !p2]))?;
                        i += 1;
                        j += 1;
                    }
                }
                Ok(())
            }
        }
    }

    /// Encodes a Boolean expression and returns its equivalent SAT literal.
    ///
    /// Returns the literal, which may be an internal proxy, or an immediate
    /// conflict as `Err((backtrack_level, clause))`. Encoding compound
    /// expressions can add auxiliary variables and clauses, but does not assert
    /// the expression. The literal can be inspected with
    /// [`SeMiTONE::get_lit_val`] or used with [`SeMiTONE::decide`].
    pub fn track_expr(&mut self, expr: impl AsRef<BoolExpr>) -> Result<Lit, Conflict> {
        self.encode_bool(expr.as_ref())
    }

    fn encode_bool(&mut self, expr: &BoolExpr) -> Result<Lit, Conflict> {
        match expr {
            BoolExpr::True => Ok(Lit::TRUE),
            BoolExpr::False => Ok(Lit::FALSE),
            BoolExpr::Var(v) => Ok(Lit::new(*v, false)),

            BoolExpr::Not(inner) => match inner.as_ref() {
                BoolExpr::Lt(a1, a2) => Ok(self.mk_ge(a1, a2, false)),
                BoolExpr::Le(a1, a2) => Ok(self.mk_ge(a1, a2, true)),
                BoolExpr::Ge(a1, a2) => Ok(self.mk_le(a1, a2, true)),
                BoolExpr::Gt(a1, a2) => Ok(self.mk_le(a1, a2, false)),
                BoolExpr::DlLt(from, to, b) => Ok(self.mk_dl_ge(*from, *to, b.clone(), false)),
                BoolExpr::DlLe(from, to, b) => Ok(self.mk_dl_ge(*from, *to, b.clone(), true)),
                BoolExpr::DlGe(from, to, b) => Ok(self.mk_dl_le(*from, *to, b.clone(), true)),
                BoolExpr::DlGt(from, to, b) => Ok(self.mk_dl_le(*from, *to, b.clone(), false)),
                _ => Ok(!self.encode_bool(inner)?),
            },

            BoolExpr::And(terms) => {
                let mut lits = Vec::with_capacity(terms.len());
                for term in terms {
                    let lit = self.encode_bool(term)?;
                    match self.get_lit_val_and_level(lit) {
                        Some((false, 0)) => return Ok(Lit::FALSE),
                        Some((true, 0)) => continue,
                        _ => {
                            if lits.contains(&!lit) {
                                return Ok(Lit::FALSE);
                            }
                            if !lits.contains(&lit) {
                                lits.push(lit);
                            }
                        }
                    }
                }

                match lits.len() {
                    0 => Ok(Lit::TRUE),
                    1 => Ok(lits[0]),
                    _ => {
                        let proxy_var = self.sat_solver.mk_var();
                        let proxy_lit = Lit::new(proxy_var, true);
                        let mut clauses = Vec::with_capacity(lits.len() + 1);

                        for &lit in &lits {
                            clauses.push(vec![!proxy_lit, lit]);
                        }

                        let mut big_clause: Vec<Lit> = lits.iter().map(|&l| !l).collect();
                        big_clause.push(proxy_lit);
                        clauses.push(big_clause);

                        self.add_clauses(clauses)?;
                        Ok(proxy_lit)
                    }
                }
            }

            BoolExpr::Or(terms) => {
                let mut lits = Vec::with_capacity(terms.len());
                for term in terms {
                    let lit = self.encode_bool(term)?;
                    match self.get_lit_val_and_level(lit) {
                        Some((true, 0)) => return Ok(Lit::TRUE),
                        Some((false, 0)) => continue,
                        _ => {
                            if lits.contains(&!lit) {
                                return Ok(Lit::TRUE);
                            }
                            if !lits.contains(&lit) {
                                lits.push(lit);
                            }
                        }
                    }
                }

                match lits.len() {
                    0 => Ok(Lit::FALSE),
                    1 => Ok(lits[0]),
                    _ => {
                        let proxy_var = self.sat_solver.mk_var();
                        let proxy_lit = Lit::new(proxy_var, true);
                        let mut clauses = Vec::with_capacity(lits.len() + 1);

                        for &lit in &lits {
                            clauses.push(vec![!lit, proxy_lit]);
                        }

                        let mut big_clause = lits;
                        big_clause.push(!proxy_lit);
                        clauses.push(big_clause);

                        self.add_clauses(clauses)?;
                        Ok(proxy_lit)
                    }
                }
            }

            BoolExpr::Implies(lhs, rhs) => {
                let l1 = self.encode_bool(lhs)?;
                if self.get_lit_val_and_level(l1) == Some((false, 0)) {
                    return Ok(Lit::TRUE);
                }
                let l2 = self.encode_bool(rhs)?;
                if self.get_lit_val_and_level(l2) == Some((true, 0)) || l1 == l2 {
                    return Ok(Lit::TRUE);
                }
                if self.get_lit_val_and_level(l1) == Some((true, 0)) {
                    return Ok(l2);
                }
                if self.get_lit_val_and_level(l2) == Some((false, 0)) {
                    return Ok(!l1);
                }
                if l1 == !l2 {
                    return Ok(l2);
                }
                let proxy = self.new_lit();
                self.add_clauses([vec![l1, proxy], vec![!l2, proxy], vec![!proxy, !l1, l2]])?;
                Ok(proxy)
            }

            BoolExpr::Lt(e1, e2) => Ok(self.mk_le(e1, e2, true)),
            BoolExpr::Le(e1, e2) => Ok(self.mk_le(e1, e2, false)),
            BoolExpr::Ge(e1, e2) => Ok(self.mk_ge(e1, e2, false)),
            BoolExpr::Gt(e1, e2) => Ok(self.mk_ge(e1, e2, true)),

            BoolExpr::Eq(e1, e2) => self.encode_eq(e1, e2),

            BoolExpr::DlLt(from, to, b) => Ok(self.mk_dl_le(*from, *to, b.clone(), true)),
            BoolExpr::DlLe(from, to, b) => Ok(self.mk_dl_le(*from, *to, b.clone(), false)),
            BoolExpr::DlGt(from, to, b) => Ok(self.mk_dl_ge(*from, *to, b.clone(), true)),
            BoolExpr::DlGe(from, to, b) => Ok(self.mk_dl_ge(*from, *to, b.clone(), false)),

            BoolExpr::DlEq(from, to, b) => self.mk_dl_eq(*from, *to, b.clone()),
        }
    }

    fn encode_eq(&mut self, expr1: &Expr, expr2: &Expr) -> Result<Lit, Conflict> {
        match (expr1, expr2) {
            (Expr::Arith(a1), Expr::Arith(a2)) => self.mk_arith_eq(a1, a2),
            (Expr::Bool(b1), Expr::Bool(b2)) => {
                let l1 = self.encode_bool(b1)?;
                let l2 = self.encode_bool(b2)?;

                if l1 == l2 {
                    return Ok(Lit::TRUE);
                }
                if l1 == !l2 {
                    return Ok(Lit::FALSE);
                }
                if let Some((val, 0)) = self.get_lit_val_and_level(l1) {
                    return Ok(if val { l2 } else { !l2 });
                }
                if let Some((val, 0)) = self.get_lit_val_and_level(l2) {
                    return Ok(if val { l1 } else { !l1 });
                }

                let p = self.new_lit();
                self.add_clauses([vec![!p, l1, !l2], vec![!p, !l1, l2], vec![p, l1, l2], vec![p, !l1, !l2]])?;
                Ok(p)
            }
            (Expr::Enum(e1), Expr::Enum(e2)) => self.mk_enum_eq(e1, e2),
            (Expr::Euf(u1), Expr::Euf(u2)) => {
                let (id1, id2) = (u1.node(), u2.node());
                if id1 == id2 {
                    return Ok(Lit::TRUE);
                }
                let (min_id, max_id) = if id1 < id2 { (id1, id2) } else { (id2, id1) };
                Ok(self.get_or_create_proxy(TheoryConstraint::EufEq(min_id, max_id)))
            }
            _ => panic!("Type mismatch in Eq: cannot compare different domains.\nLeft: {:?}\nRight: {:?}", expr1, expr2),
        }
    }

    fn mk_enum_eq(&mut self, e1: &EnumExpr, e2: &EnumExpr) -> Result<Lit, Conflict> {
        match (e1, e2) {
            (EnumExpr::Const(c1), EnumExpr::Const(c2)) => {
                if c1 == c2 {
                    Ok(Lit::TRUE)
                } else {
                    Ok(Lit::FALSE)
                }
            }
            (EnumExpr::Var(v), EnumExpr::Const(c)) | (EnumExpr::Const(c), EnumExpr::Var(v)) => Ok(self.get_or_create_proxy(TheoryConstraint::EnumEq(*v, *c))),
            (EnumExpr::Var(v1), EnumExpr::Var(v2)) => {
                if v1 == v2 {
                    return Ok(Lit::TRUE);
                }

                let common: Vec<usize> = self.enum_theory.initial_domain(*v1).intersection(self.enum_theory.initial_domain(*v2)).copied().collect();

                if common.is_empty() {
                    return Ok(Lit::FALSE);
                }

                let mut clauses = Vec::new();
                let mut lits = Vec::with_capacity(common.len());
                for val in common {
                    let p1 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v1, val));
                    let p2 = self.get_or_create_proxy(TheoryConstraint::EnumEq(*v2, val));

                    match (self.get_lit_val_and_level(p1), self.get_lit_val_and_level(p2)) {
                        (Some((false, 0)), _) | (_, Some((false, 0))) => continue,
                        (Some((true, 0)), Some((true, 0))) => return Ok(Lit::TRUE),
                        (Some((true, 0)), _) => lits.push(p2),
                        (_, Some((true, 0))) => lits.push(p1),
                        _ => {
                            let and_proxy_var = self.sat_solver.mk_var();
                            let and_proxy = Lit::new(and_proxy_var, false);

                            clauses.push(vec![!and_proxy, p1]);
                            clauses.push(vec![!and_proxy, p2]);
                            clauses.push(vec![!p1, !p2, and_proxy]);

                            lits.push(and_proxy);
                        }
                    }
                }

                match lits.len() {
                    0 => Ok(Lit::FALSE),
                    1 => {
                        self.add_clauses(clauses)?;
                        Ok(lits[0])
                    }
                    _ => {
                        let or_proxy_var = self.sat_solver.mk_var();
                        let or_proxy = Lit::new(or_proxy_var, false);

                        for &lit in &lits {
                            clauses.push(vec![!lit, or_proxy]);
                        }

                        let mut big_clause = lits;
                        big_clause.push(!or_proxy);
                        clauses.push(big_clause);

                        self.add_clauses(clauses)?;
                        Ok(or_proxy)
                    }
                }
            }
        }
    }

    #[inline]
    fn mk_le(&mut self, e1: &ArithExpr, e2: &ArithExpr, strict: bool) -> Lit {
        self.mk_ineq(e1, e2, true, strict)
    }

    #[inline]
    fn mk_ge(&mut self, e1: &ArithExpr, e2: &ArithExpr, strict: bool) -> Lit {
        self.mk_ineq(e1, e2, false, strict)
    }

    fn mk_ineq(&mut self, e1: &ArithExpr, e2: &ArithExpr, is_upper_bound: bool, strict: bool) -> Lit {
        let (vars, const_term) = self.diff(e1, e2);

        if !vars.is_empty() {
            match self.router.try_as_dl(&mut self.dl_theory, &self.lra_theory, &vars, &const_term, IneqFlags { is_upper_bound, strict, is_level0: self.sat_solver.decision_level() == 0 }) {
                RouteResult::Const(lit) => return lit,
                RouteResult::Dl(from, to, bound) => {
                    let lit = self.get_or_create_proxy(TheoryConstraint::DlLeq(from, to, bound.clone()));
                    self.router.on_dl_proxy(lit, from, to, bound);
                    return lit;
                }
                RouteResult::Lra => {
                    self.router.mark_lra_vars(&vars);
                }
            }
        }

        match vars.len() {
            0 => {
                let is_sat = if is_upper_bound { if strict { const_term.is_negative() } else { !const_term.is_positive() } } else { if strict { const_term.is_positive() } else { !const_term.is_negative() } };
                if is_sat { Lit::TRUE } else { Lit::FALSE }
            }
            1 => {
                let (var, coeff) = vars.iter().next().unwrap();
                let is_int = self.lra_theory.is_int_var(*var);
                let is_upper_for_var = is_upper_bound == coeff.is_positive();

                let bound = if is_int {
                    let val = -const_term / coeff.clone();
                    let tight_val = tighten_int_bound(val, is_upper_for_var, strict);
                    InfRational::new(Rational::Finite(tight_val), rug::Rational::from(0))
                } else {
                    let eps_shift = if strict { if is_upper_bound { rug::Rational::from(-1) } else { rug::Rational::from(1) } } else { rug::Rational::from(0) };
                    InfRational::new(Rational::Finite(-const_term / coeff.clone()), eps_shift / coeff)
                };

                if self.sat_solver.decision_level() == 0 {
                    if is_upper_for_var {
                        if self.lra_theory.ub(*var) <= &bound {
                            return Lit::TRUE;
                        }
                        if self.lra_theory.lb(*var) > &bound {
                            return Lit::FALSE;
                        }
                    } else {
                        if self.lra_theory.lb(*var) >= &bound {
                            return Lit::TRUE;
                        }
                        if self.lra_theory.ub(*var) < &bound {
                            return Lit::FALSE;
                        }
                    }
                }

                let constraint = if is_upper_for_var { TheoryConstraint::LraUb(*var, bound) } else { TheoryConstraint::LraLb(*var, bound) };
                self.get_or_create_proxy(constraint)
            }
            _ => {
                let slack = self.lra_theory.get_or_create_slack(vars);
                let is_int = self.lra_theory.is_int_var(slack);

                let bound = if is_int {
                    let tight_val = tighten_int_bound(-const_term, is_upper_bound, strict);
                    InfRational::new(Rational::Finite(tight_val), rug::Rational::from(0))
                } else {
                    let eps_shift = if strict { if is_upper_bound { rug::Rational::from(-1) } else { rug::Rational::from(1) } } else { rug::Rational::from(0) };
                    InfRational::new(Rational::Finite(-const_term), eps_shift)
                };

                if self.sat_solver.decision_level() == 0 {
                    if is_upper_bound {
                        if self.lra_theory.ub(slack) <= &bound {
                            return Lit::TRUE;
                        }
                        if self.lra_theory.lb(slack) > &bound {
                            return Lit::FALSE;
                        }
                    } else {
                        if self.lra_theory.lb(slack) >= &bound {
                            return Lit::TRUE;
                        }
                        if self.lra_theory.ub(slack) < &bound {
                            return Lit::FALSE;
                        }
                    }
                }

                let constraint = if is_upper_bound { TheoryConstraint::LraUb(slack, bound) } else { TheoryConstraint::LraLb(slack, bound) };
                self.get_or_create_proxy(constraint)
            }
        }
    }

    fn mk_arith_eq(&mut self, e1: &ArithExpr, e2: &ArithExpr) -> Result<Lit, Conflict> {
        if e1 == e2 {
            return Ok(Lit::TRUE);
        }

        let le_lit = self.mk_le(e1, e2, false);
        let ge_lit = self.mk_ge(e1, e2, false);

        match (self.get_lit_val_and_level(le_lit), self.get_lit_val_and_level(ge_lit)) {
            (Some((false, 0)), _) | (_, Some((false, 0))) => return Ok(Lit::FALSE),
            (Some((true, 0)), Some((true, 0))) => return Ok(Lit::TRUE),
            (Some((true, 0)), _) => return Ok(ge_lit),
            (_, Some((true, 0))) => return Ok(le_lit),
            _ => {}
        }

        let p = self.new_lit();
        self.add_clauses([vec![!p, le_lit], vec![!p, ge_lit], vec![!le_lit, !ge_lit, p]])?;
        Ok(p)
    }

    fn mk_dl_le(&mut self, from: DlVar, to: DlVar, bound: rug::Rational, strict: bool) -> Lit {
        let delta = if strict { rug::Rational::from(-1) } else { rug::Rational::from(0) };
        let inf_bound = InfRational::new(Rational::Finite(bound), delta);

        let constraint = TheoryConstraint::DlLeq(from, to, inf_bound);
        self.get_or_create_proxy(constraint)
    }

    fn mk_dl_ge(&mut self, from: DlVar, to: DlVar, bound: rug::Rational, strict: bool) -> Lit {
        self.mk_dl_le(to, from, -bound, strict)
    }

    fn mk_dl_eq(&mut self, from: DlVar, to: DlVar, bound: rug::Rational) -> Result<Lit, Conflict> {
        let le_lit = self.mk_dl_le(from, to, bound.clone(), false);
        let ge_lit = self.mk_dl_ge(from, to, bound, false);

        match (self.get_lit_val_and_level(le_lit), self.get_lit_val_and_level(ge_lit)) {
            (Some((false, 0)), _) | (_, Some((false, 0))) => return Ok(Lit::FALSE),
            (Some((true, 0)), Some((true, 0))) => return Ok(Lit::TRUE),
            (Some((true, 0)), _) => return Ok(ge_lit),
            (_, Some((true, 0))) => return Ok(le_lit),
            _ => {}
        }

        let p = self.new_lit();
        self.add_clauses([vec![!p, le_lit], vec![!p, ge_lit], vec![!le_lit, !ge_lit, p]])?;
        Ok(p)
    }

    fn diff(&self, e1: &ArithExpr, e2: &ArithExpr) -> (SparseRow, rug::Rational) {
        let mut vars = SparseRow::new();
        let mut const_term = rug::Rational::from(0);

        let pos_one = rug::Rational::from(1);
        let neg_one = rug::Rational::from(-1);

        let mut temp = rug::Rational::new();

        self.accumulate_expr(e1, &pos_one, &mut vars, &mut const_term, &mut temp);
        self.accumulate_expr(e2, &neg_one, &mut vars, &mut const_term, &mut temp);

        vars.retain(|_, c| *c != 0);

        (vars, const_term)
    }

    fn accumulate_expr(&self, expr: &ArithExpr, scale: &rug::Rational, vars: &mut SparseRow, const_term: &mut rug::Rational, temp: &mut rug::Rational) {
        match expr {
            ArithExpr::Const(c) => {
                temp.assign(c * scale);
                *const_term += &*temp;
            }
            ArithExpr::IntVar(var) => {
                self.accumulate_var(*var, scale, vars, temp);
            }
            ArithExpr::RealVar(var) => {
                self.accumulate_var(*var, scale, vars, temp);
            }
            ArithExpr::Add(terms) => {
                for term in terms {
                    self.accumulate_expr(term, scale, vars, const_term, temp);
                }
            }
            ArithExpr::Mul(terms) => {
                if terms.len() != 2 {
                    panic!("Only binary multiplication is supported in linear arithmetic");
                }
                let (first, second) = (&terms[0], &terms[1]);

                // Smart recursion: accept (Constant * SubExpression)
                match (first, second) {
                    (ArithExpr::Const(c), sub_expr) | (sub_expr, ArithExpr::Const(c)) => {
                        let mut new_scale = rug::Rational::new();
                        new_scale.assign(c * scale);
                        self.accumulate_expr(sub_expr, &new_scale, vars, const_term, temp);
                    }
                    _ => {
                        panic!("Non-linear arithmetic: multiplication between two non-constant expressions is not supported");
                    }
                }
            }
            ArithExpr::Div(numerator, denominator) => {
                // The denominator MUST be a constant to preserve linearity
                if let ArithExpr::Const(c) = &**denominator {
                    if c.is_zero() {
                        panic!("Division by zero detected in AST");
                    }
                    let mut div_scale = rug::Rational::new();
                    div_scale.assign(scale / c);
                    self.accumulate_expr(numerator, &div_scale, vars, const_term, temp);
                } else {
                    panic!("Non-linear arithmetic: division by a non-constant expression is not supported");
                }
            }
            ArithExpr::Neg(sub_expr) => {
                let mut neg_scale = rug::Rational::new();
                neg_scale.assign(scale * -1);
                self.accumulate_expr(sub_expr, &neg_scale, vars, const_term, temp);
            }
        }
    }

    fn accumulate_var(&self, var: ArithVar, scale: &rug::Rational, vars: &mut SparseRow, _temp: &mut rug::Rational) {
        vars.add_coeff(var, scale);
    }

    fn get_or_create_proxy(&mut self, constraint: TheoryConstraint) -> Lit {
        if let Some(sat_var) = self.registry.get_proxy(&constraint) {
            Lit::new(sat_var, false)
        } else {
            let sat_var = self.sat_solver.mk_var();
            self.registry.register(constraint, sat_var);
            Lit::new(sat_var, false)
        }
    }

    /// Adds a decision literal to the current search branch.
    ///
    /// This opens a new internal decision level and enqueues `lit` as a decision.
    /// Returns `false` only if the literal is immediately inconsistent with the
    /// current assignment.
    ///
    /// After a successful decision, call [`SeMiTONE::propagate`] to derive its
    /// consequences and detect theory conflicts.
    pub fn decide(&mut self, lit: Lit) -> bool {
        self.sat_solver.push_decision();
        self.lra_theory.push();
        self.enum_theory.push();
        self.dl_theory.push();
        self.euf_theory.push();
        self.sat_solver.enqueue_decision(lit)
    }

    /// Decides that an enum variable takes a specific value in the current branch.
    ///
    /// Convenience wrapper around [`SeMiTONE::decide`]. Returns `false` if the
    /// decision cannot be enqueued consistently.
    pub fn decide_enum(&mut self, expr: impl AsRef<EnumExpr>, value: usize) -> bool {
        let var = match expr.as_ref() {
            EnumExpr::Var(v) => *v,
            EnumExpr::Const(_) => panic!("Cannot decide on a constant value"),
        };

        let lit = self.get_or_create_proxy(TheoryConstraint::EnumEq(var, value));
        self.decide(lit)
    }

    /// Returns the current internal decision level.
    ///
    /// Level `0` corresponds to the root level (no user decision applied).
    pub fn decision_level(&self) -> usize {
        self.sat_solver.decision_level()
    }

    /// Sets the current internal decision level to `level`.
    pub fn set_assumption_level(&mut self, level: usize) {
        self.sat_solver.set_assumption_level(level);
    }

    /// Cancels all decisions and theory updates at levels deeper than `level`.
    ///
    /// This restores SAT/theory state to the requested level and drops pending
    /// notifications beyond the restored trail.
    /// Returns the list of retracted literals in reverse chronological order (LIFO).
    pub fn cancel_until(&mut self, level: usize) -> Vec<Lit> {
        let t0 = SmtProf::start();
        let retracted = self.sat_solver.cancel_until(level);
        self.lra_theory.cancel_until(level);
        self.router.on_cancel_until(level);
        self.enum_theory.cancel_until(level);
        self.dl_theory.cancel_until(level);
        self.euf_theory.cancel_until(level);
        self.notified_len = self.sat_solver.trail.len();
        self.prof.stop_cancel(t0);
        retracted
    }

    /// Returns the trail suffix starting at `from_index`.
    ///
    /// Useful for external heuristics that need to inspect newly assigned literals.
    pub fn get_trail_delta(&self, from_index: usize) -> &[Lit] {
        &self.sat_solver.trail[from_index..]
    }

    /// Returns the current size of the SAT assignment trail.
    pub fn current_trail_len(&self) -> usize {
        self.sat_solver.trail.len()
    }

    /// Returns the number of currently active user scopes (`push`/`pop`).
    pub fn user_scopes_len(&self) -> usize {
        self.sat_solver.floor_level()
    }

    /// Runs SAT + theory propagation until a fixed point or a conflict.
    ///
    /// Returns:
    /// - `Ok(())` if the current branch is feasible after propagation.
    /// - `Err((backtrack_level, no_good))` if a conflict is found.
    ///
    /// The returned `backtrack_level` is the suggested non-chronological level to
    /// backtrack to, and `no_good` is a conflict explanation suitable for learning.
    pub fn propagate(&mut self) -> Result<(), (usize, Vec<Lit>)> {
        let t = SmtProf::start();
        let res = self.propagate_inner();
        self.prof.stop_prop_total(t);
        res
    }

    fn propagate_inner(&mut self) -> Result<(), (usize, Vec<Lit>)> {
        self.prof.on_prop_call();

        let base_level = self.user_scopes_len();
        let t0 = SmtProf::start();
        let sat_res = self.sat_solver.propagate();
        self.prof.stop_sat_prop(t0);
        if let Err((bt_level, conflict)) = sat_res {
            self.prof.on_sat_conflict();
            return Err((bt_level.max(base_level), conflict));
        }
        let mut lra_changed = false;
        match self.router.flush_pending_to_lra(&self.sat_solver, &mut self.lra_theory) {
            Ok(c) => lra_changed |= c,
            Err(lemma) => {
                let t_an = SmtProf::start();
                let res = self.sat_solver.analyze_conflict(&lemma);
                self.prof.stop_analyze(t_an);
                return Err(res);
            }
        }

        while self.notified_len < self.sat_solver.trail.len() {
            let lit = self.sat_solver.trail[self.notified_len];

            if let Some(constraint) = self.registry.get_constraint(lit.var()) {
                let kind = TheoryKind::of(constraint);
                let t0 = SmtProf::start();
                let theory_result = match (constraint, lit.sign()) {
                    (TheoryConstraint::LraLb(var, bound), false) => self.lra_theory.set_lb(Some(lit), *var, bound.clone()),
                    (TheoryConstraint::LraLb(var, bound), true) => {
                        let new_bound = if self.lra_theory.is_int_var(*var) {
                            if let Rational::Finite(r) = bound.rational_part() {
                                let tight_val = tighten_int_bound(r.clone(), true, true);
                                InfRational::new(Rational::Finite(tight_val), rug::Rational::from(0))
                            } else {
                                unreachable!()
                            }
                        } else {
                            InfRational::new(bound.rational_part().clone(), if bound.infinitesimal_part().is_positive() { rug::Rational::from(0) } else { rug::Rational::from(-1) })
                        };
                        self.lra_theory.set_ub(Some(lit), *var, new_bound)
                    }
                    (TheoryConstraint::LraUb(var, bound), false) => self.lra_theory.set_ub(Some(lit), *var, bound.clone()),
                    (TheoryConstraint::LraUb(var, bound), true) => {
                        let new_bound = if self.lra_theory.is_int_var(*var) {
                            if let Rational::Finite(r) = bound.rational_part() {
                                let tight_val = tighten_int_bound(r.clone(), false, true);
                                InfRational::new(Rational::Finite(tight_val), rug::Rational::from(0))
                            } else {
                                unreachable!()
                            }
                        } else {
                            InfRational::new(bound.rational_part().clone(), if bound.infinitesimal_part().is_negative() { rug::Rational::from(0) } else { rug::Rational::from(1) })
                        };
                        self.lra_theory.set_lb(Some(lit), *var, new_bound)
                    }
                    (TheoryConstraint::EnumEq(var, val), false) => self.enum_theory.set_eq(Some(lit), *var, *val),
                    (TheoryConstraint::EnumEq(var, val), true) => self.enum_theory.set_neq(Some(lit), *var, *val),
                    (TheoryConstraint::DlLeq(from, to, bound), false) => self.dl_theory.assert_edge(*from, *to, bound.clone(), lit).and_then(|c| {
                        let m = self.router.mirror_dl_to_lra(&mut self.lra_theory, *from, *to, bound, lit, false)?;
                        lra_changed |= m;
                        Ok(c || m)
                    }),
                    (TheoryConstraint::DlLeq(from, to, bound), true) => {
                        let rat_part = bound.rational_part().clone();
                        let neg_rat = match rat_part {
                            Rational::Finite(val) => Rational::Finite(-val),
                            Rational::PositiveInf => Rational::NegativeInf,
                            Rational::NegativeInf => Rational::PositiveInf,
                        };

                        let neg_inf = -bound.infinitesimal_part().clone() - rug::Rational::from(1);
                        let neg_bound = InfRational::new(neg_rat, neg_inf);

                        self.dl_theory.assert_edge(*to, *from, neg_bound, lit).and_then(|c| {
                            let m = self.router.mirror_dl_to_lra(&mut self.lra_theory, *from, *to, bound, lit, true)?;
                            lra_changed |= m;
                            Ok(c || m)
                        })
                    }
                    (TheoryConstraint::EufEq(t1, t2), false) => {
                        self.euf_theory.merge(*t1, *t2, Some(lit));
                        self.euf_theory.propagate_congruences();
                        self.euf_theory.check_disequalities()
                    }
                    (TheoryConstraint::EufEq(t1, t2), true) => {
                        self.euf_theory.propagate_congruences();
                        self.euf_theory.assert_disequality(*t1, *t2, lit)
                    }
                };
                self.prof.stop_notify(t0, kind);

                if let Err(lemma) = theory_result {
                    self.prof.on_notify_conflict(kind);
                    let ta = SmtProf::start();
                    let res = self.sat_solver.analyze_conflict(&lemma);
                    self.prof.stop_analyze(ta);
                    return Err(res);
                }
            }
            self.notified_len += 1;
        }

        let t0 = SmtProf::start();
        let lra_res = self.lra_theory.check();
        self.prof.stop_lra_check(t0);
        if let Err(conflict) = lra_res {
            self.prof.on_lra_check_conflict();
            let ta = SmtProf::start();
            let res = self.sat_solver.analyze_conflict(&conflict);
            self.prof.stop_analyze(ta);
            return Err(res);
        }
        Ok(())
    }

    /// Returns all Boolean variables involved in the most recent conflict analysis
    /// (learned clause literals plus resolved pivot variables, for VSIDS bumping).
    pub fn last_conflict_vars(&self) -> &[BoolVar] {
        self.sat_solver.last_conflict_vars()
    }

    /// Handles a conflict discovered during probing by backtracking and learning
    /// the asserting clause (and any cascading conflicts), returning `Err` if the
    /// conflict forces backtracking below `init_level` or at level 0.
    fn recover_probe_conflict(&mut self, init_level: usize, mut bt_level: usize, mut lemma: Vec<Lit>) -> Result<(), (usize, Vec<Lit>)> {
        loop {
            if self.decision_level() == 0 || bt_level < init_level {
                return Err((bt_level, lemma));
            }
            self.cancel_until(bt_level);
            match self.add_learnt_clause(lemma) {
                Ok(()) => return Ok(()),
                Err((next_bt, next_lemma)) => {
                    bt_level = next_bt;
                    lemma = next_lemma;
                }
            }
        }
    }

    /// Probes the current branch for consistency under `assumptions` using
    /// SAT and theory propagation only (without extracting transitive theory
    /// implications).
    ///
    /// Returns:
    /// - `Ok(true)` if consistent,
    /// - `Ok(false)` if inconsistent with the current branch,
    /// - `Err((bt_level, lemma))` if a conflict forces backtracking below the entry level.
    pub fn probe(&mut self, assumptions: &[Lit]) -> Result<bool, (usize, Vec<Lit>)> {
        let init_level = self.decision_level();

        'probe_loop: loop {
            if let Err((bt_level, lemma)) = self.propagate() {
                self.recover_probe_conflict(init_level, bt_level, lemma)?;
                continue 'probe_loop;
            }

            for &lit in assumptions {
                match self.get_lit_val(lit) {
                    Some(true) => continue,
                    Some(false) => {
                        if self.decision_level() > init_level {
                            self.cancel_until(init_level);
                        }
                        return Ok(false);
                    }
                    None => {
                        self.decide(lit);
                        continue 'probe_loop;
                    }
                }
            }

            if self.decision_level() > init_level {
                self.cancel_until(init_level);
            }
            return Ok(true);
        }
    }

    /// Probes the current branch with `assumptions`, extracting transitive LRA/DL
    /// theory implications.
    ///
    /// Returns:
    /// - `Ok(Some(implied))` if consistent, where `implied` lists all literals assigned
    ///   above the entry decision level (i.e. consequences of `assumptions`),
    /// - `Ok(None)` if inconsistent with the current branch,
    /// - `Err((bt_level, lemma))` if a conflict forces backtracking below the entry level.
    pub fn probe_implied(&mut self, assumptions: &[Lit]) -> Result<Option<Vec<Lit>>, (usize, Vec<Lit>)> {
        let init_level = self.decision_level();
        let mut dl_cursor = self.dl_theory.history_len();
        let mut lra_cursor = self.lra_theory.bound_trail_len();
        let mut theory_deduced: FxHashSet<Lit> = FxHashSet::default();

        'probe_loop: loop {
            if let Err((bt_level, lemma)) = self.propagate() {
                self.recover_probe_conflict(init_level, bt_level, lemma)?;
                theory_deduced.clear();
                dl_cursor = dl_cursor.min(self.dl_theory.history_len());
                lra_cursor = lra_cursor.min(self.lra_theory.bound_trail_len());
                continue 'probe_loop;
            }

            for &lit in assumptions {
                match self.get_lit_val(lit) {
                    Some(true) => continue,
                    Some(false) => {
                        if self.decision_level() > init_level {
                            self.cancel_until(init_level);
                        }
                        return Ok(None);
                    }
                    None => {
                        self.decide(lit);
                        continue 'probe_loop;
                    }
                }
            }

            // All assumptions hold and are propagated: enqueue LRA/DL theory implications via learnt clauses.
            let deduced_clauses = self.collect_probe_theory_implications(&mut dl_cursor, &mut lra_cursor, &theory_deduced);
            if !deduced_clauses.is_empty() {
                for clause in deduced_clauses {
                    let implied_lit = clause[0];
                    if self.get_lit_val(implied_lit) == Some(true) {
                        continue;
                    }
                    theory_deduced.insert(implied_lit);
                    if let Err((bt_level, lemma)) = self.add_learnt_clause(clause) {
                        self.recover_probe_conflict(init_level, bt_level, lemma)?;
                        theory_deduced.clear();
                        dl_cursor = dl_cursor.min(self.dl_theory.history_len());
                        lra_cursor = lra_cursor.min(self.lra_theory.bound_trail_len());
                        continue 'probe_loop;
                    }
                }
                continue 'probe_loop;
            }

            let implied = if self.decision_level() > init_level { self.cancel_until(init_level) } else { Vec::new() };
            return Ok(Some(implied));
        }
    }

    /// Builds an asserting theory-explanation clause `[implied, !a_1, ..., !a_k]`,
    /// omitting level-0 antecedents and placing the highest-level false literal at index 1.
    fn build_explanation_clause(&self, implied: Lit, antecedents: &[Lit]) -> Vec<Lit> {
        let mut clause = Vec::with_capacity(antecedents.len() + 1);
        clause.push(implied);
        for &ant in antecedents {
            if self.get_lit_val_and_level(ant) == Some((true, 0)) {
                continue;
            }
            let neg = !ant;
            if !clause.contains(&neg) {
                clause.push(neg);
            }
        }
        if clause.len() > 2
            && let Some((max_idx, _)) = clause[1..].iter().enumerate().max_by_key(|&(_, &l)| self.get_lit_level(l).unwrap_or(0))
        {
            clause.swap(1, max_idx + 1);
        }
        clause
    }

    /// Collects theory-implied explanation clauses from LRA (1D bounds) and DL (transitive paths)
    /// triggered by updates since `lra_cursor` / `dl_cursor`.
    fn collect_probe_theory_implications(&self, dl_cursor: &mut usize, lra_cursor: &mut usize, theory_deduced: &FxHashSet<Lit>) -> Vec<Vec<Lit>> {
        let mut clauses = Vec::new();
        let mut seen: FxHashSet<BoolVar> = FxHashSet::default();

        // 1. Unary LRA bound propagation (per ArithVar, including slacks).
        let touched_lra = self.lra_theory.touched_vars_since(*lra_cursor);
        *lra_cursor = self.lra_theory.bound_trail_len();
        for var in touched_lra {
            let (lb_guard, lb) = &self.lra_theory.lbs[var];
            let (ub_guard, ub) = &self.lra_theory.ubs[var];
            for &(bvar, is_ub, ref bound) in self.registry.lra_proxies(var) {
                let lit = Lit::new(bvar, false);
                if self.get_lit_val(lit).is_some() || seen.contains(&bvar) {
                    continue;
                }
                let deduced = if is_ub {
                    if lb > bound {
                        Some((!lit, *lb_guard))
                    } else if ub <= bound {
                        Some((lit, *ub_guard))
                    } else {
                        None
                    }
                } else if ub < bound {
                    Some((!lit, *ub_guard))
                } else if lb >= bound {
                    Some((lit, *lb_guard))
                } else {
                    None
                };
                if let Some((implied, guard)) = deduced {
                    seen.insert(bvar);
                    let ants = guard.into_iter().collect::<Vec<_>>();
                    clauses.push(self.build_explanation_clause(implied, &ants));
                }
            }
        }

        // 2. Transitive DL propagation centered on newly asserted edges (a -> b, w_ab).
        let new_edges = self.dl_theory.new_edges_since(*dl_cursor);
        if !new_edges.is_empty() {
            let zero = InfRational::zero();
            let mut rev_cache: FxHashMap<DlVar, ShortestPaths> = FxHashMap::default();
            let mut fwd_cache: FxHashMap<DlVar, ShortestPaths> = FxHashMap::default();
            let mut path_lits = Vec::new();

            for entry in new_edges {
                // Edges deduced by this probe cannot tighten any shortest path.
                if theory_deduced.contains(&entry.literal) {
                    continue;
                }
                let rev = rev_cache.entry(entry.from).or_insert_with(|| self.dl_theory.exact_distances_with_parents(entry.from, true));
                let fwd = fwd_cache.entry(entry.to).or_insert_with(|| self.dl_theory.exact_distances_with_parents(entry.to, false));

                for (u_idx, (fwd_u, rev_u)) in fwd.dists.iter().zip(rev.dists.iter()).enumerate() {
                    let u = DlVar(u_idx);
                    let fwd_u_fin = matches!(fwd_u.rational_part(), Rational::Finite(_));
                    let rev_u_fin = matches!(rev_u.rational_part(), Rational::Finite(_));
                    if !fwd_u_fin && !rev_u_fin {
                        continue;
                    }

                    for &(bvar, v, ref w) in self.registry.dl_proxies_from(u) {
                        let lit = Lit::new(bvar, false);
                        if self.get_lit_val(lit).is_some() || seen.contains(&bvar) {
                            continue;
                        }
                        // Implied FALSE: negative cycle v ~> a -> b ~> u -> v.
                        if fwd_u_fin && matches!(rev.dists[v].rational_part(), Rational::Finite(_)) && rev.dists[v].clone() + entry.weight.clone() + fwd_u.clone() + w.clone() < zero {
                            seen.insert(bvar);
                            path_lits.clear();
                            rev.collect_path_lits(v, &mut path_lits);
                            path_lits.push(entry.literal);
                            fwd.collect_path_lits(u, &mut path_lits);
                            clauses.push(self.build_explanation_clause(!lit, &path_lits));
                            continue;
                        }
                        // Implied TRUE: shortest path u ~> a -> b ~> v has weight <= w.
                        if rev_u_fin && matches!(fwd.dists[v].rational_part(), Rational::Finite(_)) && rev_u.clone() + entry.weight.clone() + fwd.dists[v].clone() <= *w {
                            seen.insert(bvar);
                            path_lits.clear();
                            rev.collect_path_lits(u, &mut path_lits);
                            path_lits.push(entry.literal);
                            fwd.collect_path_lits(v, &mut path_lits);
                            clauses.push(self.build_explanation_clause(lit, &path_lits));
                        }
                    }
                }
            }
            *dl_cursor = self.dl_theory.history_len();
        }

        clauses
    }

    /// Returns the decision level at which the literal was assigned, if any.
    #[inline]
    pub fn get_lit_level(&self, lit: Lit) -> Option<usize> {
        self.sat_solver.lit_level(lit)
    }

    /// Returns the assigned value of a literal in the current trail.
    #[inline]
    pub fn get_lit_val(&self, lit: Lit) -> Option<bool> {
        self.sat_solver.lit_value(lit)
    }

    /// Returns the antecedent literals that caused the assignment of `lit`, if any.
    #[inline]
    pub fn get_lit_antecedents(&self, lit: Lit) -> Option<&[Lit]> {
        self.sat_solver.lit_antecedents(lit)
    }

    /// Returns the assigned value and decision level of a literal in the current trail.
    #[inline]
    pub fn get_lit_val_and_level(&self, lit: Lit) -> Option<(bool, usize)> {
        self.sat_solver.lit_value_and_level(lit)
    }

    /// Returns an iterator over all Boolean variables in the solver.
    pub fn vars(&self) -> impl ExactSizeIterator<Item = BoolVar> {
        self.sat_solver.vars()
    }

    /// Returns the assigned value of a Boolean expression when it is fully determined.
    pub fn get_bool_val(&self, expr: impl AsRef<BoolExpr>) -> Option<bool> {
        match expr.as_ref() {
            BoolExpr::True => Some(true),
            BoolExpr::False => Some(false),
            BoolExpr::Var(v) => self.sat_solver.value(*v),
            BoolExpr::Not(inner) => self.get_bool_val(inner).map(|val| !val),
            BoolExpr::And(args) => {
                let mut result = Some(true);
                for arg in args {
                    match self.get_bool_val(arg) {
                        Some(val) => {
                            if !val {
                                return Some(false);
                            }
                        }
                        None => result = None,
                    }
                }
                result
            }
            BoolExpr::Or(args) => {
                let mut result = Some(false);
                for arg in args {
                    match self.get_bool_val(arg) {
                        Some(val) => {
                            if val {
                                return Some(true);
                            }
                        }
                        None => result = None,
                    }
                }
                result
            }
            BoolExpr::Implies(lhs, rhs) => match self.get_bool_val(lhs) {
                Some(false) => Some(true),
                Some(true) => self.get_bool_val(rhs),
                None => match self.get_bool_val(rhs) {
                    Some(true) => Some(true),
                    _ => None,
                },
            },
            BoolExpr::Lt(e1, e2) => {
                let (lb1, ub1) = self.get_arith_bounds(e1)?;
                let (lb2, ub2) = self.get_arith_bounds(e2)?;
                if ub1 < lb2 {
                    Some(true)
                } else if lb1 >= ub2 {
                    Some(false)
                } else {
                    None
                }
            }
            BoolExpr::Le(e1, e2) => {
                let (lb1, ub1) = self.get_arith_bounds(e1)?;
                let (lb2, ub2) = self.get_arith_bounds(e2)?;
                if ub1 <= lb2 {
                    Some(true)
                } else if lb1 > ub2 {
                    Some(false)
                } else {
                    None
                }
            }
            BoolExpr::Ge(e1, e2) => {
                let (lb1, ub1) = self.get_arith_bounds(e1)?;
                let (lb2, ub2) = self.get_arith_bounds(e2)?;
                if lb1 >= ub2 {
                    Some(true)
                } else if ub1 < lb2 {
                    Some(false)
                } else {
                    None
                }
            }
            BoolExpr::Gt(e1, e2) => {
                let (lb1, ub1) = self.get_arith_bounds(e1)?;
                let (lb2, ub2) = self.get_arith_bounds(e2)?;
                if lb1 > ub2 {
                    Some(true)
                } else if ub1 <= lb2 {
                    Some(false)
                } else {
                    None
                }
            }
            BoolExpr::DlLt(from, to, bound) => {
                let (lb_from, ub_from) = self.get_dl_bounds(*from);
                let (lb_to, ub_to) = self.get_dl_bounds(*to);
                let bound_inf = InfRational::new(Rational::Finite(bound.clone()), rug::Rational::from(0));

                // Max possible distance: ub_to - lb_from
                // Min possible distance: lb_to - ub_from
                let max_dist = ub_to.clone() - lb_from.clone();
                let min_dist = lb_to - ub_from;

                if max_dist < bound_inf {
                    Some(true)
                } else if min_dist >= bound_inf {
                    Some(false)
                } else {
                    None
                }
            }
            BoolExpr::DlLe(from, to, bound) => {
                let (lb_from, ub_from) = self.get_dl_bounds(*from);
                let (lb_to, ub_to) = self.get_dl_bounds(*to);
                let bound_inf = InfRational::new(Rational::Finite(bound.clone()), rug::Rational::from(0));

                let max_dist = ub_to.clone() - lb_from.clone();
                let min_dist = lb_to - ub_from;

                if max_dist <= bound_inf {
                    Some(true)
                } else if min_dist > bound_inf {
                    Some(false)
                } else {
                    None
                }
            }
            BoolExpr::DlGt(from, to, bound) => {
                let (lb_from, ub_from) = self.get_dl_bounds(*from);
                let (lb_to, ub_to) = self.get_dl_bounds(*to);
                let bound_inf = InfRational::new(Rational::Finite(bound.clone()), rug::Rational::from(0));

                let max_dist = ub_to.clone() - lb_from.clone();
                let min_dist = lb_to - ub_from;

                if min_dist > bound_inf {
                    Some(true)
                } else if max_dist <= bound_inf {
                    Some(false)
                } else {
                    None
                }
            }
            BoolExpr::DlGe(from, to, bound) => {
                let (lb_from, ub_from) = self.get_dl_bounds(*from);
                let (lb_to, ub_to) = self.get_dl_bounds(*to);
                let bound_inf = InfRational::new(Rational::Finite(bound.clone()), rug::Rational::from(0));

                let max_dist = ub_to.clone() - lb_from.clone();
                let min_dist = lb_to - ub_from;

                if min_dist >= bound_inf {
                    Some(true)
                } else if max_dist < bound_inf {
                    Some(false)
                } else {
                    None
                }
            }
            BoolExpr::DlEq(from, to, bound) => {
                let (lb_from, ub_from) = self.get_dl_bounds(*from);
                let (lb_to, ub_to) = self.get_dl_bounds(*to);
                let bound_inf = InfRational::new(Rational::Finite(bound.clone()), rug::Rational::from(0));

                let max_dist = ub_to.clone() - lb_from.clone();
                let min_dist = lb_to - ub_from;

                // Exact equality means max_dist and min_dist are both exactly equal to bound
                if max_dist == bound_inf && min_dist == bound_inf {
                    Some(true)
                } else if max_dist < bound_inf || min_dist > bound_inf {
                    Some(false) // It's impossible to satisfy the equality
                } else {
                    None
                }
            }
            BoolExpr::Eq(e1, e2) => match (e1.as_ref(), e2.as_ref()) {
                (Expr::Arith(a1), Expr::Arith(a2)) => {
                    let (lb1, ub1) = self.get_arith_bounds(a1)?;
                    let (lb2, ub2) = self.get_arith_bounds(a2)?;
                    if ub1 < lb2 || ub2 < lb1 {
                        Some(false)
                    } else if lb1 == ub1 && lb2 == ub2 && lb1 == lb2 {
                        Some(true)
                    } else {
                        None
                    }
                }
                (Expr::Bool(b1), Expr::Bool(b2)) => {
                    let val1 = self.get_bool_val(b1);
                    let val2 = self.get_bool_val(b2);
                    match (val1, val2) {
                        (Some(v1), Some(v2)) => Some(v1 == v2),
                        _ => None,
                    }
                }
                (Expr::Enum(e1), Expr::Enum(e2)) => {
                    let val1 = self.get_enum_val(e1);
                    let val2 = self.get_enum_val(e2);
                    match (val1, val2) {
                        (Some(v1), Some(v2)) => Some(v1 == v2),
                        _ => None,
                    }
                }
                (Expr::Euf(u1), Expr::Euf(u2)) => (self.euf_theory.find(u1.node()) == self.euf_theory.find(u2.node())).then_some(true),
                _ => None,
            },
        }
    }

    /// Returns the current value of an arithmetic expression when it is fixed by the model.
    pub fn get_arith_val(&self, expr: impl AsRef<ArithExpr>) -> Option<InfRational> {
        match expr.as_ref() {
            ArithExpr::Const(c) => Some(InfRational::new(Rational::Finite(c.clone()), rug::Rational::from(0))),
            ArithExpr::IntVar(v) => Some(self.lra_theory.value(*v).clone()),
            ArithExpr::RealVar(v) => Some(self.router.get_real_val(*v, &self.lra_theory, &self.dl_theory)),
            ArithExpr::Add(terms) => {
                let mut sum = InfRational::new(Rational::Finite(rug::Rational::from(0)), rug::Rational::from(0));
                for term in terms {
                    sum += self.get_arith_val(term)?;
                }
                Some(sum)
            }
            ArithExpr::Neg(term) => self.get_arith_val(term).map(|val| -val),
            _ => None,
        }
    }

    /// Returns the current lower and upper bounds of an arithmetic expression when they are fixed by the model.
    pub fn get_arith_bounds(&self, expr: impl AsRef<ArithExpr>) -> Option<(InfRational, InfRational)> {
        match expr.as_ref() {
            ArithExpr::Const(c) => {
                let val = InfRational::new(Rational::Finite(c.clone()), rug::Rational::from(0));
                Some((val.clone(), val))
            }
            ArithExpr::IntVar(v) => Some((self.lra_theory.lb(*v).clone(), self.lra_theory.ub(*v).clone())),
            ArithExpr::RealVar(v) => Some(self.router.get_real_bounds(*v, &self.lra_theory, &self.dl_theory)),
            ArithExpr::Add(terms) => {
                let mut sum_lb = InfRational::new(Rational::Finite(rug::Rational::from(0)), rug::Rational::from(0));
                let mut sum_ub = sum_lb.clone();
                for term in terms {
                    let (lb, ub) = self.get_arith_bounds(term)?;
                    sum_lb += lb;
                    sum_ub += ub;
                }
                Some((sum_lb, sum_ub))
            }
            ArithExpr::Neg(term) => {
                let (lb, ub) = self.get_arith_bounds(term)?;
                Some((-ub, -lb))
            }
            _ => None,
        }
    }

    /// Returns the current value of an enum expression when it is fixed by the model.
    pub fn get_enum_val(&self, expr: impl AsRef<EnumExpr>) -> Option<usize> {
        match expr.as_ref() {
            EnumExpr::Const(c) => Some(*c),
            EnumExpr::Var(v) => {
                let domain = self.enum_theory.domain(*v);
                (domain.len() == 1).then(|| *domain.iter().next().unwrap())
            }
        }
    }

    /// Returns the current value of a difference logic variable.
    pub fn get_dl_val(&self, var: DlVar) -> InfRational {
        self.dl_theory.value(var)
    }

    /// Returns the current lower and upper bounds of a difference logic variable.
    pub fn get_dl_bounds(&self, var: DlVar) -> (InfRational, InfRational) {
        (self.dl_theory.lb(var), self.dl_theory.ub(var))
    }

    /// Opens a new incremental user scope for assertions and decisions.
    ///
    /// All constraints/decisions added after this call can be discarded by
    /// [`SeMiTONE::pop`].
    pub fn push(&mut self) {
        self.sat_solver.push();
        self.lra_theory.push();
        self.enum_theory.push();
        self.dl_theory.push();
        self.euf_theory.push();
    }

    /// Restores the previous user scope and discards assertions added in it.
    ///
    /// If no user scope is open, this is a no-op.
    ///
    /// Returns the list of retracted literals in reverse chronological order (LIFO).
    pub fn pop(&mut self) -> Option<Vec<Lit>> {
        let undone = self.sat_solver.pop()?;
        let level = self.sat_solver.decision_level();
        self.lra_theory.cancel_until(level);
        self.router.on_cancel_until(level);
        self.enum_theory.cancel_until(level);
        self.dl_theory.cancel_until(level);
        self.euf_theory.cancel_until(level);
        self.notified_len = self.sat_solver.trail.len();
        Some(undone)
    }

    /// Checks integrality of integer variables under the current rational model.
    ///
    /// Returns `Ok(())` if all integer variables are integral.
    /// Otherwise returns `Err((backtrack_level, lemma))` with either a Gomory
    /// cut or a branching disjunction for branch-and-bound.
    pub fn check_ints(&mut self) -> Result<(), (usize, Vec<Lit>)> {
        if let Err((var, val)) = self.lra_theory.check_ints() {
            trace!("Integer variable {} has fractional value {}", var, val);

            if let Some((cut_row, cut_rhs, explanation_bounds)) = self.lra_theory.new_gomory_cut() {
                let cut_slack = self.lra_theory.get_or_create_slack(cut_row);
                let bound = InfRational::new(Rational::Finite(cut_rhs), rug::Rational::from(0));
                let cut_lit = self.get_or_create_proxy(TheoryConstraint::LraLb(cut_slack, bound));

                let mut lemma = Vec::with_capacity(explanation_bounds.len() + 1);
                for constraint in explanation_bounds {
                    let proxy = self.get_or_create_proxy(constraint);
                    if self.get_lit_val_and_level(proxy) != Some((true, 0)) {
                        lemma.push(!proxy);
                    }
                }
                lemma.push(cut_lit);

                trace!("Generated global Gomory cut with {} dependencies!", lemma.len() - 1);

                if self.sat_solver.lit_value(cut_lit) != Some(true) {
                    let backtrack_level = if lemma.len() == 1 { self.user_scopes_len() } else { self.sat_solver.decision_level() };
                    return Err((backtrack_level, lemma));
                }
            }

            let Rational::Finite(inner_frac) = val.rational_part() else {
                unreachable!("Fractional variable in Branch & Bound must be finite");
            };

            let mut floor_val = inner_frac.clone();
            floor_val.floor_mut();
            let mut ceil_val = inner_frac.clone();
            ceil_val.ceil_mut();

            if floor_val == ceil_val {
                let inf_part = val.infinitesimal_part();
                if inf_part > &rug::Rational::from(0) {
                    ceil_val += rug::Rational::from(1);
                } else if inf_part < &rug::Rational::from(0) {
                    floor_val -= rug::Rational::from(1);
                }
            }

            let ub = InfRational::new(Rational::Finite(floor_val), rug::Rational::from(0));
            let lb = InfRational::new(Rational::Finite(ceil_val), rug::Rational::from(0));
            trace!("Branching on variable {}: x <= {} or x >= {}", var, ub, lb);

            let lit_ub = self.get_or_create_proxy(TheoryConstraint::LraUb(var, ub));
            let lit_lb = self.get_or_create_proxy(TheoryConstraint::LraLb(var, lb));
            let lemma = vec![lit_ub, lit_lb];

            let current_level = self.sat_solver.decision_level();
            return Err((current_level, lemma));
        }
        Ok(())
    }

    /// Simplifies the SAT solver's internal database of clauses and variables.
    pub fn simplify(&mut self) -> bool {
        self.sat_solver.simplify_db()
    }

    /// Returns a snapshot of internal solver counters and optional phase timings.
    pub fn stats(&self) -> SmtStats {
        self.prof.snapshot(self.sat_solver.num_vars(), self.sat_solver.db_stats(), self.lra_theory.total_pivots, self.lra_theory.tableau_stats())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pure_sat_resolution() {
        let mut solver = SeMiTONE::new();

        let a = solver.new_bool();
        let b = solver.new_bool();
        let c = solver.new_bool();

        // (A ∨ B) ∧ (¬B ∨ C) ∧ (¬B ∨ ¬C) ∧ (¬A)
        // With ¬A, clause (A ∨ B) forces B; then B forces both C and ¬C.
        let expr = (&a | &b) & (&!&b | &c) & (!&b | !&c) & !&a;

        let _ = solver.assert(expr);
        assert!(solver.propagate_inner().is_err(), "The solver should detect that the system is unsatisfiable");
    }

    #[test]
    fn test_early_bounding_unsat() {
        let mut solver = SeMiTONE::new();
        let x = solver.new_real();

        // x > 10 ∧ x < 5
        let expr = (x.clone().gt(10)) & (x.lt(5));

        assert!(solver.assert(expr).is_ok());
        assert!(solver.propagate_inner().is_err(), "The solver should detect that the system is unsatisfiable");
    }

    #[test]
    fn test_equality_mutually_exclusive() {
        let mut solver = SeMiTONE::new();
        let x = solver.new_real();

        // x == 5 ∧ x > 6
        let expr = (x.clone().eq(5)) & (x.gt(6));

        assert!(solver.assert(expr).is_ok());
        assert!(solver.propagate_inner().is_err(), "The solver should detect that the system is unsatisfiable");
    }

    #[test]
    fn test_simplex_system_unsat() {
        let mut solver = SeMiTONE::new();
        let x = solver.new_real();
        let y = solver.new_real();

        // x + y == 10
        let eq_expr = (x.clone() + y.clone()).eq(10);
        // x > 6
        let gt_x = x.clone().gt(6);
        // y > 6
        let gt_y = y.clone().gt(6);

        let expr = eq_expr & gt_x & gt_y;

        let _ = solver.assert(expr);
        assert!(solver.propagate_inner().is_err(), "The solver should detect that the system is unsatisfiable");
    }

    #[test]
    fn test_constant_arithmetic_evaluations() {
        let mut solver = SeMiTONE::new();

        assert!(solver.assert(ArithExpr::from(5).lt(10)).is_ok());
        assert!(solver.assert(ArithExpr::from(5).le(5)).is_ok());
        assert!(solver.assert(ArithExpr::from(10).ge(5)).is_ok());
        assert!(solver.assert(ArithExpr::from(10).gt(5)).is_ok());

        assert!(solver.assert(ArithExpr::from(10).lt(5)).is_err());
        assert!(solver.assert(ArithExpr::from(10).le(5)).is_err());
        assert!(solver.assert(ArithExpr::from(5).ge(10)).is_err());
        assert!(solver.assert(ArithExpr::from(5).gt(10)).is_err());

        assert!(solver.assert(!ArithExpr::from(10).lt(5)).is_ok());
        assert!(solver.assert(!ArithExpr::from(5).lt(10)).is_err());
    }

    #[test]
    fn test_negated_variable_inequalities() {
        let mut solver = SeMiTONE::new();
        let x = solver.new_real();

        solver.push();
        assert!(solver.assert(!x.clone().lt(5)).is_ok());
        assert!(solver.assert(x.clone().lt(4)).is_ok());
        assert!(solver.propagate_inner().is_err());
        solver.pop();

        solver.push();
        assert!(solver.assert(!x.clone().le(5)).is_ok());
        assert!(solver.assert(x.clone().le(5)).is_ok());
        assert!(solver.propagate_inner().is_err());
        solver.pop();

        solver.push();
        assert!(solver.assert(!x.clone().ge(5)).is_ok());
        assert!(solver.assert(x.clone().ge(5)).is_ok());
        assert!(solver.propagate_inner().is_err());
        solver.pop();

        solver.push();
        assert!(solver.assert(!x.clone().gt(5)).is_ok());
        assert!(solver.assert(x.clone().gt(5)).is_ok());
        assert!(solver.propagate_inner().is_err());
        solver.pop();
    }

    #[test]
    #[should_panic(expected = "Type mismatch in Eq")]
    fn test_encode_eq_type_mismatch_panic() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_bool();
        let x = solver.new_real();

        let bad_eq = BoolExpr::Eq(Box::new(Expr::Bool(a)), Box::new(Expr::Arith(x)));

        let _ = solver.assert(bad_eq);
    }

    #[test]
    fn test_enum_out_of_domain_unsat() {
        let mut solver = SeMiTONE::new();
        let e = solver.new_enum(vec![1, 2]);

        let expr = e.eq(3);

        let _ = solver.assert(expr);
        assert!(solver.propagate_inner().is_err(), "The solver should detect that the enum variable cannot take a value outside its domain");
    }

    #[test]
    fn test_enum_exhaustive_denial_integration() {
        let mut solver = SeMiTONE::new();
        let e = solver.new_enum(vec![1, 2]);

        // (e != 1) AND (e != 2)
        let expr = !(e.clone().eq(1)) & !(e.clone().eq(2));

        let _ = solver.assert(expr);
        assert!(solver.propagate_inner().is_err(), "The solver should detect that the enum variable cannot take a value outside its domain");
    }

    #[test]
    fn test_dl_chain_upper_bounds() {
        let mut solver = SeMiTONE::new();
        let zero = solver.new_dl_var(); // first difference logic variable created = reference 0 in the DL theory
        let t1 = solver.new_dl_var();
        let t2 = solver.new_dl_var();

        let _ = solver.assert(BoolExpr::DlLe(zero, t1, rug::Rational::from(10))); // t1 - zero <= 10
        let _ = solver.assert(BoolExpr::DlLe(t1, t2, rug::Rational::from(5))); // t2 - t1 <= 5

        assert!(solver.propagate_inner().is_ok());

        assert_eq!(solver.get_dl_bounds(t1).1, InfRational::from(10));
        assert_eq!(solver.get_dl_bounds(t2).1, InfRational::from(15));
        assert_eq!(solver.get_dl_bounds(t1).0, InfRational::from(Rational::NegativeInf), "no lower bound imposed");
    }

    #[test]
    fn test_dl_lower_and_upper_bound_interval() {
        let mut solver = SeMiTONE::new();
        let zero = solver.new_dl_var();
        let t1 = solver.new_dl_var();

        let _ = solver.assert(BoolExpr::DlLe(zero, t1, rug::Rational::from(8))); // t1 <= 8
        let _ = solver.assert(BoolExpr::DlGe(zero, t1, rug::Rational::from(3))); // t1 >= 3

        assert!(solver.propagate_inner().is_ok());
        assert_eq!(solver.get_dl_bounds(t1), (InfRational::from(3), InfRational::from(8)));
    }

    #[test]
    fn test_dl_eq_pins_value() {
        let mut solver = SeMiTONE::new();
        let zero = solver.new_dl_var();
        let t1 = solver.new_dl_var();

        let _ = solver.assert(BoolExpr::DlEq(zero, t1, rug::Rational::from(7)));
        assert!(solver.propagate_inner().is_ok());

        assert_eq!(solver.get_dl_bounds(t1), (InfRational::from(7), InfRational::from(7)));
    }

    #[test]
    fn test_dl_negative_cycle_conflict() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_dl_var();
        let b = solver.new_dl_var();

        // b - a <= 5 and b - a >= 10 (via a - b <= -10): irreconcilable
        let _ = solver.assert(BoolExpr::DlLe(a, b, rug::Rational::from(5)));
        let _ = solver.assert(BoolExpr::DlLe(b, a, rug::Rational::from(-10)));

        assert!(solver.propagate_inner().is_err(), "the negative cycle must produce a conflict");
    }

    #[test]
    fn test_dl_strict_boundary_conflict() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_dl_var();
        let b = solver.new_dl_var();

        // b - a <= 0 (non-strict) and a - b < 0, i.e. b - a > 0 (strict):
        // the weights sum to 0 but the conflict must be detected via the infinitesimal trick
        let _ = solver.assert(BoolExpr::DlLe(a, b, rug::Rational::from(0)));
        let _ = solver.assert(BoolExpr::DlLt(b, a, rug::Rational::from(0)));

        assert!(solver.propagate_inner().is_err());
    }

    #[test]
    fn test_dl_non_strict_boundary_is_sat() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_dl_var();
        let b = solver.new_dl_var();

        let _ = solver.assert(BoolExpr::DlLe(a, b, rug::Rational::from(0)));
        let _ = solver.assert(BoolExpr::DlLe(b, a, rug::Rational::from(0)));

        assert!(solver.propagate_inner().is_ok());
        assert_eq!(solver.get_dl_bounds(b), solver.get_dl_bounds(a), "b == a == 0");
    }

    #[test]
    fn test_dl_backtracking_via_push_pop() {
        let mut solver = SeMiTONE::new();
        let zero = solver.new_dl_var();
        let t1 = solver.new_dl_var();

        solver.push();
        let _ = solver.assert(BoolExpr::DlLe(zero, t1, rug::Rational::from(4)));
        assert!(solver.propagate_inner().is_ok());
        assert_eq!(solver.get_dl_bounds(t1).1, InfRational::from(4));
        solver.pop();

        assert_eq!(solver.get_dl_bounds(t1).1, InfRational::from(Rational::PositiveInf), "the constraint must disappear after the pop");
    }

    #[test]
    fn test_dl_negated_le_forces_strict_gt() {
        // `assert(!expr)` goes through the catch-all branch of `assert_internal`, which negates
        // at the SAT level the literal already registered for DlLe (it does not call mk_dl_ge).
        // This exercises the `(DlLeq(..), false)` branch of `propagate()`.
        let mut solver = SeMiTONE::new();
        let a = solver.new_dl_var();
        let b = solver.new_dl_var();

        let neg_le = BoolExpr::Not(Box::new(BoolExpr::DlLe(a, b, rug::Rational::from(4))));
        let _ = solver.assert(neg_le);
        assert!(solver.propagate_inner().is_ok());

        let (lb_b, _) = solver.get_dl_bounds(b);
        assert!(lb_b > InfRational::from(4), "!(b - a <= 4) must imply b - a > 4, found lb(b) = {:?}", lb_b);
    }

    #[test]
    fn test_lit_level_tracking_across_decisions() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_bool();
        let b = solver.new_bool();

        let lit_a = solver.track_expr(&a).unwrap();
        let lit_b = solver.track_expr(&b).unwrap();

        assert_eq!(solver.get_lit_val_and_level(lit_a), None);
        assert_eq!(solver.get_lit_level(lit_b), None);

        // Assignment at level 0
        assert!(solver.assert(&a).is_ok());
        assert!(solver.propagate_inner().is_ok());
        assert_eq!(solver.get_lit_val_and_level(lit_a), Some((true, 0)));

        // Decision at level 1
        assert!(solver.decide(!lit_b));
        assert!(solver.propagate_inner().is_ok());
        assert_eq!(solver.get_lit_val_and_level(lit_b), Some((false, 1)));

        // Backtrack to level 0
        solver.cancel_until(0);
        assert_eq!(solver.get_lit_val_and_level(lit_a), Some((true, 0)));
        assert_eq!(solver.get_lit_val_and_level(lit_b), None);
    }

    #[test]
    fn test_level_zero_pruning_avoids_proxy_allocation() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_bool();
        let b = solver.new_bool();

        let lit_a = solver.track_expr(&a).unwrap();
        let lit_b = solver.track_expr(&b).unwrap();

        // Assign `a` to true at level 0
        assert!(solver.assert(&a).is_ok());
        assert!(solver.propagate_inner().is_ok());

        let vars_before = solver.num_vars();

        // `a ∧ b` with `a` true at level 0 should collapse to `b`
        let and_lit = solver.track_expr(&a & &b).unwrap();
        assert_eq!(and_lit, lit_b);
        assert_eq!(solver.num_vars(), vars_before);

        // `¬a ∧ b` with `a` true at level 0 should collapse to `Lit::FALSE`
        let false_and_lit = solver.track_expr(!&a & b.clone()).unwrap();
        assert_eq!(false_and_lit, Lit::FALSE);
        assert_eq!(solver.get_lit_val_and_level(false_and_lit), Some((false, 0)));
        assert_eq!(solver.num_vars(), vars_before);

        // `a ∨ b` with `a` true at level 0 should collapse to `Lit::TRUE`
        let or_lit = solver.track_expr(&a | &b).unwrap();
        assert_eq!(or_lit, Lit::TRUE);
        assert_eq!(solver.get_lit_val_and_level(or_lit), Some((true, 0)));
        assert_eq!(solver.num_vars(), vars_before);

        let _ = lit_a;
    }

    #[test]
    fn test_dl_conflict_lemma_polarities_and_backtrack() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_dl_var();
        let b = solver.new_dl_var();

        // Level 0 constraint: b - a <= 5
        assert!(solver.assert(BoolExpr::DlLe(a, b, rug::Rational::from(5))).is_ok());
        assert!(solver.propagate_inner().is_ok());

        // Simulate a resolver rho -> (b - a >= 10), incompatible with b - a <= 5
        let rho = solver.new_lit();
        let dl_cnstr = solver.track_expr(BoolExpr::DlGe(a, b, rug::Rational::from(10))).unwrap();
        assert!(solver.add_clause([!rho, dl_cnstr]).is_ok());
        assert!(solver.propagate_inner().is_ok());

        // Level 1: decide(rho)
        assert!(solver.decide(rho));
        let prop_res = solver.propagate_inner();
        assert!(prop_res.is_err(), "Activating rho must generate a conflict in Difference Logic");

        let (bt_level, lemma) = prop_res.unwrap_err();
        assert_eq!(bt_level, 0);

        // Before backtracking, all literals in `lemma` must be FALSE in the current state
        for &lit in &lemma {
            assert_eq!(solver.get_lit_val(lit), Some(false), "Literal {} in the conflict lemma should be Some(false), but is {:?}", lit, solver.get_lit_val(lit));
        }

        // Backtrack and learn the lemma (as in backtrack_and_learn of chronoxide)
        solver.cancel_until(bt_level);
        assert!(solver.add_clause(lemma).is_ok());
        assert!(solver.propagate_inner().is_ok());

        // After learning the lemma and propagating at level 0, both dl_cnstr and rho must be false!
        assert_eq!(solver.get_lit_val_and_level(dl_cnstr), Some((false, 0)), "dl_cnstr must be forced to false at level 0");
        assert_eq!(solver.get_lit_val_and_level(rho), Some((false, 0)), "rho must be forced to false by unit propagation");
    }

    #[test]
    fn test_theory_conflict_reduces_to_1uip_directly() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_dl_var();
        let b = solver.new_dl_var();
        let c = solver.new_dl_var();

        // Level 1: decide r1, which imposes c - a <= 5
        let r1 = solver.new_lit();
        let c_ac = solver.track_expr(BoolExpr::DlLe(a, c, rug::Rational::from(5))).unwrap();
        assert!(solver.add_clause([!r1, c_ac]).is_ok());
        assert!(solver.decide(r1));
        assert!(solver.propagate_inner().is_ok());

        // Level 2: unrelated decision (to verify the non-chronological jump from 3 to 1)
        let dummy = solver.new_lit();
        assert!(solver.decide(dummy));
        assert!(solver.propagate_inner().is_ok());

        // Level 3: decide r2, which propagates TWO DL constraints:
        // b - a >= 4 (a - b <= -4) AND c - b >= 4 (b - c <= -4)
        // Together with c - a <= 5 (from level 1), they form a negative cycle (5 - 4 - 4 = -3 < 0)
        // with TWO literals at level 3.
        let r2 = solver.new_lit();
        let c_ab = solver.track_expr(BoolExpr::DlGe(a, b, rug::Rational::from(4))).unwrap();
        let c_bc = solver.track_expr(BoolExpr::DlGe(b, c, rug::Rational::from(4))).unwrap();
        assert!(solver.add_clause([!r2, c_ab]).is_ok());
        assert!(solver.add_clause([!r2, c_bc]).is_ok());

        assert!(solver.decide(r2));
        let err = solver.propagate_inner().expect_err("The DL cycle must cause a conflict at level 3");

        let (bt_level, lemma) = err;
        // Thanks to analyze_conflict (1-UIP), c_ab and c_bc resolve to !r2,
        // so bt_level must be 1 (the level of r1/c_ac), NOT 2 (3 - 1)!
        assert_eq!(bt_level, 1, "The conflict must jump directly to level 1 via 1-UIP");
        assert_eq!(lemma[0], !r2, "The first literal in the lemma must be the 1-UIP !r2");

        solver.cancel_until(bt_level);
        assert!(solver.add_clause(lemma).is_ok());
        assert_eq!(solver.get_lit_val_and_level(r2), Some((false, 1)), "!r2 must be propagated immediately at level 1");
    }

    #[test]
    fn test_probe_implied_lra_unary_bounds_and_sat_chaining() {
        let mut solver = SeMiTONE::new();
        let x = solver.new_real();
        let y = solver.new_real();

        // Force `x` and `y` onto LraTheory via a 2-variable linear sum (slack variable).
        let sum_bound = solver.track_expr((x.clone() + y.clone()).le(100)).unwrap();
        assert!(solver.add_clause([sum_bound]).is_ok());

        let r1 = solver.new_lit();
        let r2 = solver.new_lit();
        let r3 = solver.new_lit();

        let x_le_2 = solver.track_expr(x.clone().le(2)).unwrap();
        let x_ge_5 = solver.track_expr(x.clone().ge(5)).unwrap();
        let x_ge_8 = solver.track_expr(x.clone().ge(8)).unwrap();
        let x_le_10 = solver.track_expr(x.clone().le(10)).unwrap();

        // r1 => (x <= 2), r2 => (x >= 5), r3 => (x >= 8)
        assert!(solver.add_clause([!r1, x_le_2]).is_ok());
        assert!(solver.add_clause([!r2, x_ge_5]).is_ok());
        assert!(solver.add_clause([!r3, x_ge_8]).is_ok());
        assert!(solver.propagate().is_ok());

        // Probing `r1` must simultaneously deduce !x_ge_5, !x_ge_8, x_le_10 and chain to !r2, !r3.
        let implied = solver.probe_implied(&[r1]).expect("probe should not fail below level 0").expect("r1 must be consistent");
        assert!(implied.contains(&!x_ge_5), "x <= 2 must falsify x >= 5");
        assert!(implied.contains(&!x_ge_8), "x <= 2 must falsify x >= 8");
        assert!(implied.contains(&x_le_10), "x <= 2 must entail x <= 10");
        assert!(implied.contains(&!r2), "BCP must propagate !r2 from !x_ge_5");
        assert!(implied.contains(&!r3), "BCP must propagate !r3 from !x_ge_8");

        // Probe must leave the solver cleanly restored at level 0.
        assert_eq!(solver.decision_level(), 0);
        assert_eq!(solver.get_lit_val(r1), None);
        assert_eq!(solver.get_lit_val(r2), None);
        assert_eq!(solver.get_lit_val(r3), None);
    }

    #[test]
    fn test_probe_implied_dl_transitive_interval_separation_and_entailment() {
        let mut solver = SeMiTONE::new();
        let s1 = solver.new_dl_var();
        let e1 = solver.new_dl_var();
        let s2 = solver.new_dl_var();
        let e2 = solver.new_dl_var();

        // Level-0 minimum durations: e1 - s1 >= 5 and e2 - s2 >= 5.
        assert!(solver.assert(BoolExpr::DlGe(s1, e1, rug::Rational::from(5))).is_ok());
        assert!(solver.assert(BoolExpr::DlGe(s2, e2, rug::Rational::from(5))).is_ok());

        // r1 => (e1 <= s2), r2 => (e2 <= s1).
        let r1 = solver.new_lit();
        let r2 = solver.new_lit();
        let e1_le_s2 = solver.track_expr(BoolExpr::DlLe(s2, e1, rug::Rational::from(0))).unwrap();
        let e2_le_s1 = solver.track_expr(BoolExpr::DlLe(s1, e2, rug::Rational::from(0))).unwrap();
        // Transitive entailment target: s1 <= s2 - 5 (i.e. s1 - s2 <= -5).
        let s1_le_s2_minus_5 = solver.track_expr(BoolExpr::DlLe(s2, s1, rug::Rational::from(-5))).unwrap();

        assert!(solver.add_clause([!r1, e1_le_s2]).is_ok());
        assert!(solver.add_clause([!r2, e2_le_s1]).is_ok());
        assert!(solver.propagate().is_ok());

        let implied = solver.probe_implied(&[r1]).expect("probe should not fail below level 0").expect("r1 must be consistent");
        assert!(implied.contains(&!e2_le_s1), "4-node DL cycle must falsify e2 <= s1");
        assert!(implied.contains(&!r2), "BCP must deduce !r2 from !e2_le_s1");
        assert!(implied.contains(&s1_le_s2_minus_5), "transitive DL path must entail s1 - s2 <= -5");
        assert_eq!(solver.decision_level(), 0);
    }

    #[test]
    fn test_probe_implied_dl_strict_inequality_boundary() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_dl_var();
        let b = solver.new_dl_var();
        let c = solver.new_dl_var();

        // Level-0: a <= b (i.e. a - b <= 0).
        assert!(solver.assert(BoolExpr::DlLe(b, a, rug::Rational::from(0))).is_ok());

        let b_le_c = solver.track_expr(BoolExpr::DlLe(c, b, rug::Rational::from(0))).unwrap();
        let b_lt_c = solver.track_expr(BoolExpr::DlLt(c, b, rug::Rational::from(0))).unwrap();
        let c_le_a = solver.track_expr(BoolExpr::DlLe(a, c, rug::Rational::from(0))).unwrap();
        assert!(solver.propagate().is_ok());

        // Non-strict `b <= c` allows a == b == c, so `c <= a` must NOT be falsified.
        let implied_le = solver.probe_implied(&[b_le_c]).unwrap().expect("b <= c is consistent");
        assert!(!implied_le.contains(&!c_le_a), "non-strict cycle of weight 0 must not falsify c <= a");

        // Strict `b < c` creates an infinitesimal negative cycle with `a <= b` and `c <= a`.
        let implied_lt = solver.probe_implied(&[b_lt_c]).unwrap().expect("b < c is consistent");
        assert!(implied_lt.contains(&!c_le_a), "strict cycle of weight -eps must falsify c <= a");
    }

    #[test]
    fn test_probe_implied_cascading_cross_theory_conflict_kills_assumption() {
        let mut solver = SeMiTONE::new();
        let s1 = solver.new_dl_var();
        let e1 = solver.new_dl_var();
        let s2 = solver.new_dl_var();
        let e2 = solver.new_dl_var();
        let x = solver.new_real();
        let y = solver.new_real();

        assert!(solver.assert(BoolExpr::DlGe(s1, e1, rug::Rational::from(5))).is_ok());
        assert!(solver.assert(BoolExpr::DlGe(s2, e2, rug::Rational::from(5))).is_ok());

        let r1 = solver.new_lit();
        let r2 = solver.new_lit();
        let r3 = solver.new_lit();

        let e1_le_s2 = solver.track_expr(BoolExpr::DlLe(s2, e1, rug::Rational::from(0))).unwrap();
        let e2_le_s1 = solver.track_expr(BoolExpr::DlLe(s1, e2, rug::Rational::from(0))).unwrap();
        let sum_le_10 = solver.track_expr((x.clone() + y.clone()).le(10)).unwrap();
        let x_ge_6 = solver.track_expr(x.clone().ge(6)).unwrap();
        let y_ge_6 = solver.track_expr(y.clone().ge(6)).unwrap();

        // r1 => (e1 <= s2) ∧ (x >= 6) ∧ (y >= 6)
        // r2 => (e2 <= s1), r3 => (x + y <= 10), and (r2 ∨ r3).
        // Probing r1: DL falsifies e2 <= s1 -> !r2 -> r3 -> Simplex conflict with x >= 6 ∧ y >= 6.
        assert!(solver.add_clause([!r1, e1_le_s2]).is_ok());
        assert!(solver.add_clause([!r1, x_ge_6]).is_ok());
        assert!(solver.add_clause([!r1, y_ge_6]).is_ok());
        assert!(solver.add_clause([!r2, e2_le_s1]).is_ok());
        assert!(solver.add_clause([!r3, sum_le_10]).is_ok());
        assert!(solver.add_clause([r2, r3]).is_ok());
        assert!(solver.propagate().is_ok());

        let res = solver.probe_implied(&[r1]).expect("conflict at level 1 should backtrack to level 0");
        assert_eq!(res, None, "cascading DL -> SAT -> LRA conflict must refute r1");
        assert_eq!(solver.decision_level(), 0);
        assert_eq!(solver.get_lit_val_and_level(r1), Some((false, 0)), "!r1 must be learnt at level 0");
    }

    #[test]
    fn test_probe_implied_explanation_clause_is_sound_across_backtrack() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_dl_var();
        let b = solver.new_dl_var();
        let c = solver.new_dl_var();

        // a -> b (5), b -> c (3), c -> a (-10) are pairwise SAT but jointly UNSAT.
        let l_ab = solver.track_expr(BoolExpr::DlLe(a, b, rug::Rational::from(5))).unwrap();
        let l_bc = solver.track_expr(BoolExpr::DlLe(b, c, rug::Rational::from(3))).unwrap();
        let l_ca = solver.track_expr(BoolExpr::DlLe(c, a, rug::Rational::from(-10))).unwrap();
        assert!(solver.propagate().is_ok());

        // Level 1: decide l_ab, then probe l_bc.
        assert!(solver.decide(l_ab));
        assert!(solver.propagate().is_ok());

        let implied = solver.probe_implied(&[l_bc]).expect("probe at level 1 should stay at level 1").expect("l_ab ∧ l_bc is consistent");
        assert!(implied.contains(&!l_ca), "l_ab ∧ l_bc must deduce !l_ca");
        assert_eq!(solver.decision_level(), 1);
        assert_eq!(solver.get_lit_val(l_bc), None);
        assert_eq!(solver.get_lit_val(l_ca), None);

        // Backtrack to level 0: retracting l_ab must leave `l_bc ∧ l_ca` satisfiable.
        // This fails if the learnt explanation clause wrongly omitted `!l_ab`.
        solver.cancel_until(0);
        assert!(solver.decide(l_bc));
        assert!(solver.propagate().is_ok());
        assert!(solver.decide(l_ca));
        assert!(solver.propagate().is_ok(), "l_bc ∧ l_ca must remain SAT once l_ab is retracted");
    }

    #[test]
    fn test_implies_enum_eq_zero_proxies_and_arc_consistency() {
        let mut solver = SeMiTONE::new();
        let g = solver.new_bool();
        let e1 = solver.new_enum([1, 2, 3, 4]);
        let e2 = solver.new_enum([2, 3, 4, 5]);

        let vars_before = solver.num_vars();
        assert!(solver.assert(g.implies(e1.clone().eq(e2.clone()))).is_ok());
        assert_eq!(solver.num_vars(), vars_before, "Implies on Enum Eq must not allocate Tseitin proxies");
        assert!(solver.propagate().is_ok());

        let g_lit = solver.track_expr(&g).unwrap();
        let e1_eq_1 = solver.track_expr(e1.clone().eq(1)).unwrap();
        let e1_eq_2 = solver.track_expr(e1.clone().eq(2)).unwrap();
        let e2_eq_2 = solver.track_expr(e2.clone().eq(2)).unwrap();
        let e2_eq_5 = solver.track_expr(e2.clone().eq(5)).unwrap();

        assert!(solver.decide(g_lit));
        assert!(solver.propagate().is_ok());
        assert_eq!(solver.get_lit_val(e1_eq_1), Some(false));
        assert_eq!(solver.get_lit_val(e2_eq_5), Some(false));

        assert!(solver.decide(!e1_eq_2));
        assert!(solver.propagate().is_ok());
        assert_eq!(solver.get_lit_val(e2_eq_2), Some(false), "arc consistency must propagate e2 != 2 via BCP");
    }

    #[test]
    fn test_assert_implies_returns_false_and_short_circuits_conjunction() {
        let mut solver = SeMiTONE::new();
        let e1 = solver.new_enum([1, 2]);
        let e2 = solver.new_enum([3, 4]);
        let x = solver.new_real();
        let y = solver.new_real();
        let g = solver.new_lit();

        let vars_before = solver.num_vars();
        // First conjunct kills `g` at level 0; second conjunct must be skipped without allocating DL/LRA proxies.
        let kept = solver.assert_implies(g, e1.eq(e2) & x.eq(y)).unwrap();
        assert!(!kept, "assert_implies must report false when guard is immediately falsified");
        assert_eq!(solver.get_lit_val_and_level(g), Some((false, 0)));
        assert_eq!(solver.num_vars(), vars_before, "short-circuit must avoid creating proxies for remaining conjuncts");
    }

    #[test]
    fn test_implies_conjunctive_antecedent_and_negated_implies() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_bool();
        let b = solver.new_bool();
        let x = solver.new_real();
        let y = solver.new_real();

        let _ = solver.track_expr(x.clone().le(y.clone())).unwrap();
        let _ = solver.track_expr(x.clone().ge(y.clone())).unwrap();
        let vars_before = solver.num_vars();

        // (a ∧ b) => (x == y) must flatten the antecedent without creating an AND proxy.
        assert!(solver.assert((&a & &b).implies(x.clone().eq(y.clone()))).is_ok());
        assert_eq!(solver.num_vars(), vars_before);

        // !(a => b)  <=>  a ∧ !b
        let c = solver.new_bool();
        let d = solver.new_bool();
        assert!(solver.assert(!c.implies(&d)).is_ok());
        assert!(solver.propagate().is_ok());
        assert_eq!(solver.get_bool_val(&c), Some(true));
        assert_eq!(solver.get_bool_val(&d), Some(false));
    }

    #[test]
    fn test_implies_reified_and_get_bool_val() {
        let mut solver = SeMiTONE::new();
        let a = solver.new_bool();
        let b = solver.new_bool();
        let imp = a.implies(&b);

        let imp_lit = solver.track_expr(&imp).unwrap();
        let a_lit = solver.track_expr(&a).unwrap();
        let b_lit = solver.track_expr(&b).unwrap();

        assert!(solver.decide(!imp_lit));
        assert!(solver.propagate().is_ok());
        assert_eq!(solver.get_lit_val(a_lit), Some(true));
        assert_eq!(solver.get_lit_val(b_lit), Some(false));
        assert_eq!(solver.get_bool_val(&imp), Some(false));

        solver.cancel_until(0);
        assert!(solver.decide(!a_lit));
        assert!(solver.propagate().is_ok());
        assert_eq!(solver.get_lit_val(imp_lit), Some(true));
        assert_eq!(solver.get_bool_val(&imp), Some(true));
    }
}
