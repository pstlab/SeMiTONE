use crate::{dl_theory::DlVar, enum_theory::EnumVar, euf_theory::EufNode, lra_theory::ArithVar, rational::InfRational, sat_solver::BoolVar};
use rustc_hash::FxHashMap;

pub struct ProxyRegistry {
    pub(super) proxy_to_constraint: FxHashMap<BoolVar, TheoryConstraint>,
    pub(super) constraint_to_proxy: FxHashMap<TheoryConstraint, BoolVar>,
    pub(super) lra_by_var: FxHashMap<ArithVar, Vec<(BoolVar, bool, InfRational)>>,
    pub(super) dl_by_from: FxHashMap<DlVar, Vec<(BoolVar, DlVar, InfRational)>>,
}

impl ProxyRegistry {
    pub fn new() -> Self {
        Self {
            proxy_to_constraint: FxHashMap::default(),
            constraint_to_proxy: FxHashMap::default(),
            lra_by_var: FxHashMap::default(),
            dl_by_from: FxHashMap::default(),
        }
    }

    pub fn get_proxy(&self, constraint: &TheoryConstraint) -> Option<BoolVar> {
        self.constraint_to_proxy.get(constraint).copied()
    }

    pub fn get_constraint(&self, var: BoolVar) -> Option<&TheoryConstraint> {
        self.proxy_to_constraint.get(&var)
    }

    pub(super) fn lra_proxies(&self, var: ArithVar) -> &[(BoolVar, bool, InfRational)] {
        self.lra_by_var.get(&var).map_or(&[], Vec::as_slice)
    }

    pub(super) fn dl_proxies_from(&self, from: DlVar) -> &[(BoolVar, DlVar, InfRational)] {
        self.dl_by_from.get(&from).map_or(&[], Vec::as_slice)
    }

    pub fn register(&mut self, constraint: TheoryConstraint, var: BoolVar) {
        match &constraint {
            TheoryConstraint::LraUb(v, b) => self.lra_by_var.entry(*v).or_default().push((var, true, b.clone())),
            TheoryConstraint::LraLb(v, b) => self.lra_by_var.entry(*v).or_default().push((var, false, b.clone())),
            TheoryConstraint::DlLeq(from, to, b) => self.dl_by_from.entry(*from).or_default().push((var, *to, b.clone())),
            _ => {}
        }
        self.proxy_to_constraint.insert(var, constraint.clone());
        self.constraint_to_proxy.insert(constraint, var);
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum TheoryConstraint {
    LraLb(ArithVar, InfRational),
    LraUb(ArithVar, InfRational),
    EnumEq(EnumVar, usize),
    DlLeq(DlVar, DlVar, InfRational),
    EufEq(EufNode, EufNode),
}
