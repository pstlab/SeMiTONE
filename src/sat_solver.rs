use std::{
    collections::VecDeque,
    fmt, mem,
    ops::{self, Index, IndexMut},
};
use tracing::trace;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BoolVar(usize);

impl<T> Index<BoolVar> for Vec<T> {
    type Output = T;
    fn index(&self, var: BoolVar) -> &Self::Output {
        &self[var.0]
    }
}

impl<T> IndexMut<BoolVar> for Vec<T> {
    fn index_mut(&mut self, var: BoolVar) -> &mut Self::Output {
        &mut self[var.0]
    }
}

impl fmt::Display for BoolVar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "b{}", self.0)
    }
}

#[derive(Clone, Copy)]
struct Watcher {
    clause: usize,
    blocker: Lit,
}

pub type Conflict = (usize, Vec<Lit>);

pub(super) struct SatSolver {
    assigns: Vec<Option<bool>>,       // Current assignments of boolean variables (None = unassigned, Some(true/false) = assigned)
    clauses: Vec<Clause>,             // List of clauses in the solver
    watches: Vec<Vec<Watcher>>,       // Watch lists for each literal (positive and negative)
    reason: Vec<Option<usize>>,       // Reason for each variable's assignment
    seen: Vec<bool>,                  // Temporary storage for conflict analysis
    analyze_toclear: Vec<BoolVar>,    // Temporary storage for conflict analysis
    prop_q: VecDeque<Lit>,            // Queue of literals to propagate
    pub(super) trail: Vec<Lit>,       // Trail of assigned literals for backtracking
    pub(super) trail_lim: Vec<usize>, // Indices in the trail where decisions were made
    level: Vec<Option<usize>>,        // Decision level for each variable
    user_scopes: Vec<(usize, usize)>, // Stack of user-defined scopes (start index in trail, decision level)

    clause_mark: Vec<u8>,
    analyze_stack: Vec<usize>,
    lbd_seen: Vec<u32>,
    lbd_stamp: u32,
    num_learnts: usize,
    learnts_since_reduce: usize,
    reduce_interval: usize,

    assumption_level: usize,
    db_reductions: usize,
    clauses_deleted: usize,
    learnt_added: usize,
    learnt_lits_sum: usize,
    learnt_lbd_sum: usize,
}

impl SatSolver {
    pub(super) fn new() -> Self {
        let mut sat = SatSolver {
            assigns: Vec::new(),
            clauses: Vec::new(),
            watches: Vec::new(),
            reason: Vec::new(),
            seen: Vec::new(),
            analyze_toclear: Vec::new(),
            prop_q: VecDeque::new(),
            trail: Vec::new(),
            trail_lim: Vec::new(),
            level: Vec::new(),
            user_scopes: Vec::new(),

            clause_mark: Vec::new(),
            analyze_stack: Vec::new(),
            lbd_seen: Vec::new(),
            lbd_stamp: 0,
            num_learnts: 0,
            learnts_since_reduce: 0,
            reduce_interval: 2000,

            assumption_level: 0,
            db_reductions: 0,
            clauses_deleted: 0,
            learnt_added: 0,
            learnt_lits_sum: 0,
            learnt_lbd_sum: 0,
        };
        sat.mk_var();
        sat.enqueue(Lit::TRUE, None);
        let _ = sat.propagate();
        sat
    }

    pub(super) fn mk_var(&mut self) -> BoolVar {
        let idx = BoolVar(self.assigns.len());
        trace!("Creating new variable {}", idx);
        self.assigns.push(None);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new()); // For the negated literal
        self.reason.push(None);
        self.seen.push(false);
        self.level.push(None);
        self.clause_mark.push(0);
        idx
    }

    pub fn vars(&self) -> impl ExactSizeIterator<Item = BoolVar> {
        (0..self.assigns.len()).map(BoolVar)
    }

    pub(super) fn num_vars(&self) -> usize {
        self.assigns.len()
    }

    pub(super) fn push_decision(&mut self) {
        assert!(self.prop_q.is_empty(), "Cannot push decision level while propagation queue is not empty");
        self.trail_lim.push(self.trail.len());
    }

    pub(super) fn push(&mut self) {
        self.push_decision();
        self.user_scopes.push((self.decision_level(), self.clauses.len()));
    }

    pub(super) fn floor_level(&self) -> usize {
        self.user_scopes.last().map_or(0, |&(level, _)| level)
    }

    pub(super) fn pop(&mut self) -> Option<Vec<Lit>> {
        let (scope_level, clauses_len) = self.user_scopes.pop()?;
        let undone = self.cancel_until(scope_level - 1);
        for watch_list in self.watches.iter_mut() {
            watch_list.retain(|w| w.clause < clauses_len);
        }
        self.clauses.truncate(clauses_len);
        self.num_learnts = self.clauses.iter().filter(|c| c.learnt).count();
        Some(undone)
    }

    pub(super) fn enqueue_decision(&mut self, lit: Lit) -> bool {
        assert!(self.lit_value(lit).is_none(), "Cannot decide on an already assigned literal: {}", lit);
        self.enqueue(lit, None)
    }

    pub(super) fn propagate(&mut self) -> Result<(), Conflict> {
        while let Some(lit) = self.prop_q.pop_front() {
            let falsified = !lit;
            let falsified_index = falsified.index();
            let mut watches = mem::take(&mut self.watches[falsified_index]);
            let mut keep = 0;
            let mut conflict = None;

            for i in 0..watches.len() {
                let w = watches[i];
                // Fast path: clause already satisfied by blocker, no access to `self.clauses`.
                if self.lit_value(w.blocker) == Some(true) {
                    watches[keep] = w;
                    keep += 1;
                    continue;
                }

                let clause_idx = w.clause;
                let lits = &mut self.clauses[clause_idx].lits;
                if lits[0] == falsified {
                    lits.swap(0, 1);
                }

                let first = lits[0];
                let new_w = Watcher { clause: clause_idx, blocker: first };
                if first != w.blocker && lit_val(&self.assigns, first) == Some(true) {
                    watches[keep] = new_w;
                    keep += 1;
                    continue;
                }

                let mut found_replacement = false;
                for j in 2..lits.len() {
                    let next_lit = lits[j];
                    if lit_val(&self.assigns, next_lit) != Some(false) {
                        lits.swap(1, j);
                        self.watches[next_lit.index()].push(new_w);
                        found_replacement = true;
                        break;
                    }
                }

                if found_replacement {
                    continue;
                }

                watches[keep] = new_w;
                keep += 1;
                if !self.enqueue(first, Some(clause_idx)) {
                    let tail = watches.len() - (i + 1);
                    watches.copy_within((i + 1).., keep);
                    keep += tail;
                    self.prop_q.clear();
                    conflict = Some(clause_idx);
                    break;
                }
            }

            watches.truncate(keep);
            self.watches[falsified_index] = watches;

            if let Some(clause_idx) = conflict {
                let confl_lits = self.clauses[clause_idx].lits.clone();
                return Err(self.analyze_conflict(&confl_lits));
            }
        }
        Ok(())
    }

    pub(super) fn last_conflict_vars(&self) -> &[BoolVar] {
        &self.analyze_toclear
    }

    pub(super) fn analyze_conflict(&mut self, confl_lits: &[Lit]) -> Conflict {
        self.analyze_toclear.clear();
        let floor = self.floor_level();
        let conflict_level = confl_lits.iter().filter_map(|l| self.level(l.var())).max().unwrap_or(0);
        if conflict_level <= floor {
            return (floor, confl_lits.to_vec());
        }

        let mut path_c = 0;
        let mut p_lit = None; // Option<Lit>
        let mut learnt = vec![Lit::new(BoolVar(0), false)];
        let mut index = self.trail.len();
        let mut confl = 0;

        loop {
            if p_lit.is_some() && self.clauses[confl].learnt && self.clauses[confl].lbd > 2 {
                self.update_clause_lbd(confl);
            }
            let clause_lits = if p_lit.is_none() { confl_lits } else { &self.clauses[confl].lits[1..] };

            for &q in clause_lits {
                let var = q.var();
                let lvl = self.level(var).unwrap_or(0);

                if !self.seen[var] && lvl > 0 {
                    self.seen[var] = true;
                    self.analyze_toclear.push(var);

                    if lvl >= conflict_level {
                        path_c += 1;
                    } else {
                        learnt.push(q);
                    }
                }
            }

            loop {
                index -= 1;
                if self.seen[self.trail[index].var()] {
                    break;
                }
            }

            let next_p = self.trail[index];
            p_lit = Some(next_p);
            confl = self.reason[next_p.var()].unwrap_or_default();
            self.seen[next_p.var()] = false;
            path_c -= 1;

            if path_c == 0 {
                break;
            }
        }

        learnt[0] = !p_lit.unwrap();

        let mut abstract_levels: u64 = 0;
        for &lit in &learnt[1..] {
            let lvl = self.level[lit.var()].unwrap_or(0);
            abstract_levels |= 1u64 << (lvl & 63);
        }

        let mut j = 1;
        for i in 1..learnt.len() {
            let var = learnt[i].var();
            if !self.lit_redundant(var, abstract_levels) {
                learnt[j] = learnt[i];
                j += 1;
            }
        }
        learnt.truncate(j);

        let mut bt_level = 0;
        if learnt.len() > 1 {
            let mut max_i = 1;
            let mut max_level = self.level(learnt[1].var()).unwrap_or(0);

            for (i, lit) in learnt.iter().enumerate().skip(2) {
                let l = self.level(lit.var()).unwrap_or(0);
                if l > max_level {
                    max_level = l;
                    max_i = i;
                }
            }

            learnt.swap(1, max_i);
            bt_level = max_level;
        }

        for &var in &self.analyze_toclear {
            self.seen[var] = false;
        }

        (bt_level.max(floor), learnt)
    }

    fn lit_redundant(&mut self, var: BoolVar, abstract_levels: u64) -> bool {
        let Some(reason_idx) = self.reason[var] else {
            return false;
        };
        let top = self.analyze_toclear.len();
        self.analyze_stack.clear();
        self.analyze_stack.push(reason_idx);

        while let Some(c_idx) = self.analyze_stack.pop() {
            let len = self.clauses[c_idx].lits.len();
            for i in 1..len {
                let q_var = self.clauses[c_idx].lits[i].var();
                let lvl = self.level[q_var].unwrap_or(0);
                if !self.seen[q_var] && lvl > 0 {
                    let level_ok = (abstract_levels & (1u64 << (lvl & 63))) != 0;
                    if level_ok && let Some(q_reason) = self.reason[q_var] {
                        self.seen[q_var] = true;
                        self.analyze_toclear.push(q_var);
                        self.analyze_stack.push(q_reason);
                    } else {
                        for &v in &self.analyze_toclear[top..] {
                            self.seen[v] = false;
                        }
                        self.analyze_toclear.truncate(top);
                        return false;
                    }
                }
            }
        }
        true
    }

    fn enqueue(&mut self, lit: Lit, reason: Option<usize>) -> bool {
        trace!("Enqueue {}{}", lit, reason.map_or("".to_string(), |r| format!(" (reason: {})", r)));
        match self.lit_value(lit) {
            None => {
                self.assigns[lit.var()] = if lit.sign() { Some(false) } else { Some(true) };
                self.level[lit.var()] = Some(self.decision_level());
                self.reason[lit.var()] = reason;
                self.trail.push(lit);
                self.prop_q.push_back(lit);
                true
            }
            Some(value) => value,
        }
    }

    pub(super) fn add_clause(&mut self, lits: impl IntoIterator<Item = Lit>) -> Result<(), Conflict> {
        self.add_clause_internal(lits, false)
    }

    pub(super) fn add_learnt_clause(&mut self, lits: impl IntoIterator<Item = Lit>) -> Result<(), Conflict> {
        self.add_clause_internal(lits, true)
    }

    #[inline]
    fn lit_watch_key(&self, l: Lit) -> (u8, usize) {
        let lvl = self.level[l.var()].unwrap_or(0);
        match self.lit_value(l) {
            Some(true) => (0u8, lvl),
            None => (1, 0),
            Some(false) => (2, usize::MAX - lvl),
        }
    }

    pub(super) fn set_assumption_level(&mut self, level: usize) {
        self.assumption_level = level.min(self.decision_level());
    }

    fn update_clause_lbd(&mut self, clause_idx: usize) {
        self.lbd_stamp = self.lbd_stamp.wrapping_add(1);
        if self.lbd_stamp == 0 {
            self.lbd_seen.fill(0);
            self.lbd_stamp = 1;
        }
        let mut lbd = 0u32;
        let mut has_assumption = false;
        for &lit in &self.clauses[clause_idx].lits {
            if let Some(lvl) = self.level[lit.var()]
                && lvl > 0
            {
                if lvl <= self.assumption_level {
                    has_assumption = true;
                } else {
                    if self.lbd_seen.len() <= lvl {
                        self.lbd_seen.resize(lvl + 1, 0);
                    }
                    if self.lbd_seen[lvl] != self.lbd_stamp {
                        self.lbd_seen[lvl] = self.lbd_stamp;
                        lbd += 1;
                    }
                }
            }
        }
        if has_assumption {
            lbd += 1;
        }
        if lbd > 0 && lbd < self.clauses[clause_idx].lbd {
            self.clauses[clause_idx].lbd = lbd;
        }
    }

    fn compute_lbd(&mut self, lits: &[Lit]) -> u32 {
        self.lbd_stamp = self.lbd_stamp.wrapping_add(1);
        if self.lbd_stamp == 0 {
            self.lbd_seen.fill(0);
            self.lbd_stamp = 1;
        }
        let mut lbd = 0u32;
        let mut has_assumption = false;
        for &lit in lits {
            match self.level[lit.var()] {
                Some(lvl) if lvl > self.assumption_level => {
                    if self.lbd_seen.len() <= lvl {
                        self.lbd_seen.resize(lvl + 1, 0);
                    }
                    if self.lbd_seen[lvl] != self.lbd_stamp {
                        self.lbd_seen[lvl] = self.lbd_stamp;
                        lbd += 1;
                    }
                }
                Some(lvl) if lvl > 0 => {
                    has_assumption = true;
                }
                Some(_) => {}
                None => lbd += 1,
            }
        }
        if has_assumption {
            lbd += 1;
        }
        lbd.max(1)
    }

    fn add_clause_internal(&mut self, lits: impl IntoIterator<Item = Lit>, learnt: bool) -> Result<(), Conflict> {
        let mut simplified_lits = Vec::new();
        let mut tautology = false;

        for lit in lits {
            match self.lit_value(lit) {
                Some(true) if self.level[lit.var()] == Some(0) => {
                    tautology = true;
                    break;
                }
                Some(false) if self.level[lit.var()] == Some(0) => continue,
                _ => {
                    let bit = if lit.sign() { 2u8 } else { 1u8 };
                    let m = self.clause_mark[lit.var()];
                    if m == (bit ^ 3) {
                        tautology = true;
                        break;
                    }
                    if m == 0 {
                        self.clause_mark[lit.var()] = bit;
                        simplified_lits.push(lit);
                    }
                }
            }
        }
        for &l in &simplified_lits {
            self.clause_mark[l.var()] = 0;
        }
        if tautology {
            return Ok(());
        }

        match simplified_lits.len() {
            0 => return Err((self.floor_level(), simplified_lits)),
            1 => {
                let floor = self.floor_level();
                let lit = simplified_lits[0];
                let lvl = self.level[lit.var()].unwrap_or(0);
                match self.lit_value(lit) {
                    Some(true) if lvl <= floor => return Ok(()),
                    Some(false) if lvl <= floor => return Err((floor, simplified_lits)),
                    _ => {}
                }
                if self.decision_level() > floor {
                    return Err((floor, simplified_lits));
                }
                let enqueued = self.enqueue(lit, None);
                debug_assert!(enqueued);
            }
            _ => {
                // Linear selection of the 2 best watches at positions 0 and 1.
                let mut best0 = 0usize;
                let mut key0 = self.lit_watch_key(simplified_lits[0]);
                let mut best1 = 1usize;
                let mut key1 = self.lit_watch_key(simplified_lits[1]);
                if key1 < key0 {
                    mem::swap(&mut best0, &mut best1);
                    mem::swap(&mut key0, &mut key1);
                }
                for (i, &lit) in simplified_lits.iter().enumerate().skip(2) {
                    let k = self.lit_watch_key(lit);
                    if k < key0 {
                        best1 = best0;
                        key1 = key0;
                        best0 = i;
                        key0 = k;
                    } else if k < key1 {
                        best1 = i;
                        key1 = k;
                    }
                }
                simplified_lits.swap(0, best0);
                if best1 == 0 {
                    best1 = best0;
                }
                simplified_lits.swap(1, best1);

                let first = simplified_lits[0];
                let second = simplified_lits[1];

                if self.lit_value(first) == Some(false) {
                    return Err(self.analyze_conflict(&simplified_lits));
                }

                let is_unit = self.lit_value(first).is_none() && self.lit_value(second) == Some(false);
                if is_unit {
                    let assert_level = self.level[second.var()].unwrap_or(0).max(self.floor_level());
                    if self.decision_level() > assert_level {
                        return Err((assert_level, simplified_lits));
                    }
                }

                let lbd = if learnt { self.compute_lbd(&simplified_lits) } else { 0 };

                if learnt && self.learnts_since_reduce >= self.reduce_interval {
                    self.reduce_db();
                }

                let clause_len = simplified_lits.len();
                let clause_index = self.clauses.len();
                let clause = Clause { lits: simplified_lits, learnt, lbd };
                trace!("Adding clause {}: {}", clause_index, clause);

                self.watches[clause.lits[0].index()].push(Watcher { clause: clause_index, blocker: clause.lits[1] });
                self.watches[clause.lits[1].index()].push(Watcher { clause: clause_index, blocker: clause.lits[0] });
                self.clauses.push(clause);

                if learnt {
                    self.num_learnts += 1;
                    self.learnts_since_reduce += 1;
                    self.learnt_added += 1;
                    self.learnt_lits_sum += clause_len;
                    self.learnt_lbd_sum += lbd as usize;
                }

                if is_unit {
                    let enqueued = self.enqueue(first, Some(clause_index));
                    debug_assert!(enqueued);
                }
            }
        }
        Ok(())
    }

    /// Returns the assigned value of a variable, if any.
    #[inline]
    pub(super) fn value(&self, var: BoolVar) -> Option<bool> {
        self.assigns[var]
    }

    /// Returns the assigned value of a literal, if any.
    #[inline]
    pub(super) fn lit_value(&self, lit: Lit) -> Option<bool> {
        let val = self.value(lit.var());
        if lit.sign() { val.map(|v| !v) } else { val }
    }

    /// Returns the decision level at which a variable was assigned, if any.
    #[inline]
    pub(super) fn level(&self, var: BoolVar) -> Option<usize> {
        self.level[var]
    }

    /// Returns the decision level at which a literal was assigned, if any.
    #[inline]
    pub(super) fn lit_level(&self, lit: Lit) -> Option<usize> {
        self.level(lit.var())
    }

    /// Returns the assigned value and decision level of a literal in the current trail, if assigned.
    #[inline]
    pub(super) fn lit_value_and_level(&self, lit: Lit) -> Option<(bool, usize)> {
        let val = self.lit_value(lit)?;
        let lvl = self.level(lit.var()).expect("Level should be set for assigned variable");
        Some((val, lvl))
    }

    /// Returns the antecedent literals that caused the assignment of `lit`, if any.
    pub(super) fn lit_antecedents(&self, lit: Lit) -> Option<&[Lit]> {
        let clause_idx = self.reason[lit.var()]?;
        Some(&self.clauses[clause_idx].lits[1..])
    }

    /// Returns the current decision level of the solver.
    pub(super) fn decision_level(&self) -> usize {
        self.trail_lim.len()
    }

    /// Cancels assignments until the specified decision level, returning the retracted literals.
    pub(super) fn cancel_until(&mut self, level: usize) -> Vec<Lit> {
        trace!("Canceling until level {}", level);
        let mut retracted = Vec::new();
        while self.decision_level() > level {
            let lim = self.trail_lim.pop().unwrap();
            while self.trail.len() > lim {
                let lit = self.trail.pop().expect("Trail underflow while canceling until level");
                trace!("Undoing assignment of {}", lit);
                self.assigns[lit.var()] = None;
                self.reason[lit.var()] = None;
                self.level[lit.var()] = None;
                retracted.push(lit);
            }
        }
        self.prop_q.retain(|l| self.assigns[l.var()] == Some(!l.sign()));
        self.assumption_level = self.assumption_level.min(level);
        retracted
    }

    pub(super) fn reduce_db(&mut self) -> usize {
        self.learnts_since_reduce = 0;
        self.reduce_interval += 300;

        let old_len = self.clauses.len();
        let mut locked = vec![false; old_len];
        for &lit in &self.trail {
            if let Some(r) = self.reason[lit.var()] {
                locked[r] = true;
            }
        }

        let mut candidates: Vec<usize> = self.clauses.iter().enumerate().filter_map(|(idx, c)| (c.learnt && !locked[idx] && c.lbd > 2 && c.lits.len() > 2).then_some(idx)).collect();

        if candidates.len() < 2 {
            return 0;
        }

        // Sort by quality: prefer clauses with low LBD, shorter length, and more recent (higher index).
        // Delete the worse half.
        candidates.sort_unstable_by_key(|&idx| (self.clauses[idx].lbd, self.clauses[idx].lits.len(), std::cmp::Reverse(idx)));

        let mut delete = vec![false; old_len];
        let to_delete = &candidates[candidates.len() / 2..];
        for &idx in to_delete {
            delete[idx] = true;
        }
        let num_deleted = to_delete.len();

        let mut remap = vec![None; old_len];
        let mut new_clauses = Vec::with_capacity(old_len - num_deleted);
        for (old_idx, clause) in mem::take(&mut self.clauses).into_iter().enumerate() {
            if !delete[old_idx] {
                remap[old_idx] = Some(new_clauses.len());
                new_clauses.push(clause);
            }
        }
        self.clauses = new_clauses;
        self.num_learnts -= num_deleted;
        self.db_reductions += 1;
        self.clauses_deleted += num_deleted;

        for r in &mut self.reason {
            if let Some(old_idx) = *r {
                *r = Some(remap[old_idx].expect("locked reason clause must not be deleted"));
            }
        }

        for wl in &mut self.watches {
            wl.retain_mut(|w| {
                if let Some(new_idx) = remap[w.clause] {
                    w.clause = new_idx;
                    true
                } else {
                    false
                }
            });
        }

        if !self.user_scopes.is_empty() {
            let mut prefix = Vec::with_capacity(old_len + 1);
            let mut acc = 0usize;
            prefix.push(0);
            for m in &remap {
                if m.is_some() {
                    acc += 1;
                }
                prefix.push(acc);
            }
            for (_, scope_clauses_len) in &mut self.user_scopes {
                *scope_clauses_len = prefix[*scope_clauses_len];
            }
        }

        num_deleted
    }

    /// Simplifies the clauses in the solver.
    pub(super) fn simplify_db(&mut self) -> bool {
        assert_eq!(self.decision_level(), 0, "simplify_db should only be called at decision level 0");

        if self.propagate().is_err() {
            return false;
        }

        for lit in &self.trail {
            self.reason[lit.var()] = None;
        }

        let mut clauses = mem::take(&mut self.clauses);
        clauses.retain_mut(|c| !c.simplify(self));
        self.clauses = clauses;
        self.num_learnts = self.clauses.iter().filter(|c| c.learnt).count();

        for w in self.watches.iter_mut() {
            w.clear();
        }
        for (idx, c) in self.clauses.iter().enumerate() {
            debug_assert!(c.lits.len() >= 2, "unit/empty clause survived root propagation");
            self.watches[c.lits[0].index()].push(Watcher { clause: idx, blocker: c.lits[1] });
            self.watches[c.lits[1].index()].push(Watcher { clause: idx, blocker: c.lits[0] });
        }
        true
    }

    pub(super) fn db_stats(&self) -> (usize, usize, usize, usize, usize, usize, usize) {
        (self.clauses.len(), self.num_learnts, self.db_reductions, self.clauses_deleted, self.learnt_added, self.learnt_lits_sum, self.learnt_lbd_sum)
    }
}

#[inline(always)]
fn lit_val(assigns: &[Option<bool>], lit: Lit) -> Option<bool> {
    let val = assigns[lit.var().0];
    if lit.sign() { val.map(|v| !v) } else { val }
}

impl fmt::Display for SatSolver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "Assignments:")?;
        for (i, val) in self.assigns.iter().enumerate() {
            if let Some(v) = val {
                writeln!(f, "  b{} = {}", i, v)?;
            } else {
                writeln!(f, "  b{} = unassigned", i)?;
            }
        }
        writeln!(f, "Clauses:")?;
        for (i, clause) in self.clauses.iter().enumerate() {
            writeln!(f, "  {}: {}", i, clause)?;
        }
        Ok(())
    }
}

// Compact encoding: x = var*2 + sign_bit, where sign_bit=1 means negated (MiniSat convention).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Lit {
    x: usize,
}

impl Lit {
    pub fn new(var: BoolVar, sign: bool) -> Self {
        Lit { x: var.0 * 2 + sign as usize }
    }

    /// Variable index.
    pub fn var(self) -> BoolVar {
        BoolVar(self.x >> 1)
    }

    /// True if this is a negated literal.
    pub fn sign(self) -> bool {
        self.x & 1 != 0
    }

    /// Compact integer index suitable for watch-list indexing (MiniSat's toInt).
    pub(super) fn index(self) -> usize {
        self.x
    }

    pub const TRUE: Lit = Lit { x: 0 };
    pub const FALSE: Lit = Lit { x: 1 };
}

impl ops::Not for Lit {
    type Output = Self;

    fn not(self) -> Self {
        Lit { x: self.x ^ 1 }
    }
}

impl fmt::Display for Lit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.sign() { write!(f, "¬{}", self.var()) } else { write!(f, "{}", self.var()) }
    }
}

pub(super) struct Clause {
    lits: Vec<Lit>, // List of literals in the clause
    learnt: bool,   // True if this clause was learned during conflict analysis
    lbd: u32,       // Literal Block Distance (LBD) score for the clause, used for clause deletion heuristics
}

impl Clause {
    /// Simplifies the clause by removing literals that are already satisfied or falsified at decision level 0.
    /// Returns true if the clause is satisfied, false otherwise.
    fn simplify(&mut self, sat: &SatSolver) -> bool {
        if self.lits.iter().any(|&l| sat.lit_value(l) == Some(true)) {
            return true;
        }
        self.lits.retain(|&l| sat.lit_value(l).is_none());
        false
    }
}

impl fmt::Display for Clause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let lits: Vec<String> = self.lits.iter().map(|l| l.to_string()).collect();
        write!(f, "({})", lits.join(" ∨ "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn decide(sat: &mut SatSolver, lit: Lit) -> Result<(), Conflict> {
        sat.push_decision();
        sat.enqueue_decision(lit);
        sat.propagate()
    }

    #[test]
    fn unit_clause_at_decision_level_returns_conflict_to_backtrack() {
        let mut sat = SatSolver::new();
        let var = sat.mk_var();

        sat.push_decision();
        assert_eq!(sat.floor_level(), 0);

        let lit = Lit::new(var, false);

        let result = sat.add_clause([lit]);
        assert_eq!(result, Err((0, vec![lit])));

        sat.cancel_until(0);
        assert_eq!(sat.decision_level(), 0);

        let retry_result = sat.add_clause([lit]);
        assert_eq!(retry_result, Ok(()));

        assert_eq!(sat.level(var), Some(0));
        assert_eq!(sat.lit_value(lit), Some(true));
    }

    #[test]
    fn test_conflict_analysis() {
        let mut sat = SatSolver::new();
        let b1 = sat.mk_var();
        let b2 = sat.mk_var();
        let b3 = sat.mk_var();
        let b4 = sat.mk_var();
        let b5 = sat.mk_var();
        let b6 = sat.mk_var();
        let b7 = sat.mk_var();
        let b8 = sat.mk_var();
        let b9 = sat.mk_var();

        // [(b1 ∨ b2) ∧ (b1 ∨ b3 ∨ b7) ∧ (¬b2 ∨ ¬b3 ∨ b4) ∧ (¬b4 ∨ b5 ∨ b8) ∧ (¬b4 ∨ b6 ∨ b9) ∧ (¬b5 ∨ ¬b6)]
        assert!(sat.add_clause([Lit::new(b1, false), Lit::new(b2, false)]).is_ok());
        assert!(sat.add_clause([Lit::new(b1, false), Lit::new(b3, false), Lit::new(b7, false)]).is_ok());
        assert!(sat.add_clause([Lit::new(b2, true), Lit::new(b3, true), Lit::new(b4, false)]).is_ok());
        assert!(sat.add_clause([Lit::new(b4, true), Lit::new(b5, false), Lit::new(b8, false)]).is_ok());
        assert!(sat.add_clause([Lit::new(b4, true), Lit::new(b6, false), Lit::new(b9, false)]).is_ok());
        assert!(sat.add_clause([Lit::new(b5, true), Lit::new(b6, true)]).is_ok());

        // Decision: ¬b7
        decide(&mut sat, Lit::new(b7, true)).expect("Should be able to decide ¬b7");
        // Decision: ¬b8
        decide(&mut sat, Lit::new(b8, true)).expect("Should be able to decide ¬b8");
        // Decision: ¬b9
        decide(&mut sat, Lit::new(b9, true)).expect("Should be able to decide ¬b9");
        // Decision: ¬b1
        let result = decide(&mut sat, Lit::new(b1, true));
        assert!(result.is_err());
        let (bt_level, conflict_clause) = result.unwrap_err();
        assert_eq!(bt_level, 3);
        assert!(conflict_clause.contains(&Lit::new(b4, true)));
        assert!(conflict_clause.contains(&Lit::new(b8, false)));
        assert!(conflict_clause.contains(&Lit::new(b9, false)));
        sat.cancel_until(bt_level);
        assert!(sat.add_clause(conflict_clause).is_ok());
    }

    #[test]
    fn simplify_removes_satisfied_clauses_and_false_literals() {
        let mut sat = SatSolver::new();
        let (a, b, c, d) = (sat.mk_var(), sat.mk_var(), sat.mk_var(), sat.mk_var());
        let (la, lb, lc, ld) = (Lit::new(a, false), Lit::new(b, false), Lit::new(c, false), Lit::new(d, false));

        assert!(sat.add_clause([la, lb]).is_ok()); // -> (a ∨ b)
        assert!(sat.add_clause([!la, lc, ld]).is_ok()); // -> (c ∨ d)
        assert!(sat.add_clause([!la, lb, lc]).is_ok()); // -> (b ∨ c)
        assert!(sat.add_clause([la]).is_ok()); // -> (a) should simplify the other clauses

        assert!(sat.simplify_db());
        assert_eq!(sat.clauses.len(), 2);
        assert!(sat.clauses.iter().all(|cl| cl.lits.len() == 2));

        decide(&mut sat, !lc).expect("no conflict");
        assert_eq!(sat.lit_value(ld), Some(true));
        assert_eq!(sat.lit_value(lb), Some(true));
    }
}
