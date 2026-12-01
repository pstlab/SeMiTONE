use semitone::{SeMiTONE, ast::ArithExpr, rational::Rational};

fn c(n: i64) -> ArithExpr {
    ArithExpr::Const(rug::Rational::from(n))
}

fn val_f64(smt: &SeMiTONE, expr: &ArithExpr) -> f64 {
    match smt.get_arith_val(expr).expect("missing value").rational_part() {
        Rational::Finite(r) => r.to_f64(),
        other => panic!("expected finite rational, got {other:?}"),
    }
}

#[test]
fn mixed_dl_chain_and_lra_unsat() {
    let mut smt = SeMiTONE::new();
    let (x, y, z) = (smt.new_real(), smt.new_real(), smt.new_real());

    // Pure DL chain: x <= 1, y - x <= 2, z - y <= 2  =>  x <= 1, z <= 5  =>  x + z <= 6.
    let l1 = smt.track_expr(&x.le(&c(1))).unwrap();
    let l2 = smt.track_expr(&y.le(&ArithExpr::Add(vec![x.clone(), c(2)]))).unwrap();
    let l3 = smt.track_expr(&z.le(&ArithExpr::Add(vec![y.clone(), c(2)]))).unwrap();
    smt.add_clause([l1]).unwrap();
    smt.add_clause([l2]).unwrap();
    smt.add_clause([l3]).unwrap();
    smt.propagate().unwrap();

    // General LRA constraint touching endpoints x and z (y is the bridge).
    let l4 = smt.track_expr(&c(10).le(&ArithExpr::Add(vec![x, z]))).unwrap();
    let res = smt.add_clause([l4]).and_then(|_| smt.propagate());
    assert!(res.is_err(), "transitive DL chain + LRA constraint must be UNSAT");
}

#[test]
fn mixed_dl_chain_and_lra_sat_model_is_consistent() {
    let mut smt = SeMiTONE::new();
    let (x, y, z) = (smt.new_real(), smt.new_real(), smt.new_real());

    let l1 = smt.track_expr(&x.le(&c(5))).unwrap();
    let l2 = smt.track_expr(&y.le(&ArithExpr::Add(vec![x.clone(), c(2)]))).unwrap();
    let l3 = smt.track_expr(&z.le(&ArithExpr::Add(vec![y.clone(), c(2)]))).unwrap();
    let l4 = smt.track_expr(&c(12).le(&ArithExpr::Add(vec![x.clone(), z.clone()]))).unwrap();

    for lit in [l1, l2, l3, l4] {
        smt.add_clause([lit]).unwrap();
    }
    smt.propagate().unwrap();

    let (vx, vy, vz) = (val_f64(&smt, &x), val_f64(&smt, &y), val_f64(&smt, &z));
    assert!(vx <= 5.0 + 1e-9, "x={vx}");
    assert!(vy - vx <= 2.0 + 1e-9, "y-x={}", vy - vx);
    assert!(vz - vy <= 2.0 + 1e-9, "z-y={}", vz - vy);
    assert!(vx + vz >= 12.0 - 1e-9, "x+z={}", vx + vz);
}

#[test]
fn promotion_at_positive_decision_level_preserves_level0_dl_bounds_after_backtrack() {
    let mut smt = SeMiTONE::new();
    let (x, y) = (smt.new_real(), smt.new_real());
    let b = smt.new_bool();
    let b_lit = smt.track_expr(&b).unwrap();

    // Level 0: pure DL bounds (x <= 1, y - x <= 2  =>  x + y <= 4).
    let l_x = smt.track_expr(&x.le(&c(1))).unwrap();
    let l_yx = smt.track_expr(&y.le(&ArithExpr::Add(vec![x.clone(), c(2)]))).unwrap();
    smt.add_clause([l_x]).unwrap();
    smt.add_clause([l_yx]).unwrap();
    smt.propagate().unwrap();

    // Branch to level 1 and trigger promotion of x, y into LRA with a satisfiable constraint.
    smt.decide(b_lit);
    smt.propagate().unwrap();
    assert_eq!(smt.decision_level(), 1);

    let sum_xy = ArithExpr::Add(vec![x.clone(), y.clone()]);
    let l_sat = smt.track_expr(&c(2).le(&sum_xy)).unwrap();
    smt.add_clause([!b_lit, l_sat]).unwrap();
    smt.propagate().unwrap();

    // Backtrack to level 0: level-0 DL bounds must survive in LRA!
    smt.cancel_until(0);
    smt.propagate().unwrap();

    // Now assert x + y >= 6 at level 0: must conflict with x <= 1 and y - x <= 2.
    let l_unsat = smt.track_expr(&c(6).le(&sum_xy)).unwrap();
    let res = smt.add_clause([l_unsat]).and_then(|_| smt.propagate());
    assert!(res.is_err(), "level-0 DL bounds were lost after level>0 promotion + backtrack");
}

#[test]
fn negated_dl_proxy_strict_inequality_mirrored_to_lra() {
    let mut smt = SeMiTONE::new();
    let (x, y) = (smt.new_real(), smt.new_real());

    // Create DL proxy for `y - x <= 2`, then assert its negation (`y - x > 2`).
    let l_yx = smt.track_expr(&y.le(&ArithExpr::Add(vec![x.clone(), c(2)]))).unwrap();
    let l_x = smt.track_expr(&c(1).le(&x)).unwrap();
    smt.add_clause([!l_yx]).unwrap();
    smt.add_clause([l_x]).unwrap();
    smt.propagate().unwrap();

    // Since x >= 1 and y > x + 2 >= 3, we have x + y > 4; `x + y <= 4` must be UNSAT.
    let l_sum = smt.track_expr(&ArithExpr::Add(vec![x, y]).le(&c(4))).unwrap();
    let res = smt.add_clause([l_sum]).and_then(|_| smt.propagate());
    assert!(res.is_err(), "negated DL strict inequality must conflict with LRA upper bound");
}

#[test]
fn disjoint_pure_dl_and_lra_components_coexist() {
    let mut smt = SeMiTONE::new();
    let (t1, t2) = (smt.new_real(), smt.new_real());
    let (a, b, d) = (smt.new_real(), smt.new_real(), smt.new_real());

    // Pure DL component: t1 >= 0, t2 - t1 >= 5, t2 <= 10.
    let c1 = smt.track_expr(&c(0).le(&t1)).unwrap();
    let c2 = smt.track_expr(&ArithExpr::Add(vec![t1.clone(), c(5)]).le(&t2)).unwrap();
    let c3 = smt.track_expr(&t2.le(&c(10))).unwrap();

    // Disjoint LRA component: a + b + d == 10, a >= 2, b >= 2, d >= 2.
    let sum = ArithExpr::Add(vec![a.clone(), b.clone(), d.clone()]);
    let c4 = smt.track_expr(&sum.eq(&c(10))).unwrap();
    let c5 = smt.track_expr(&c(2).le(&a)).unwrap();
    let c6 = smt.track_expr(&c(2).le(&b)).unwrap();
    let c7 = smt.track_expr(&c(2).le(&d)).unwrap();

    for lit in [c1, c2, c3, c4, c5, c6, c7] {
        smt.add_clause([lit]).unwrap();
    }
    smt.propagate().unwrap();

    let (vt1, vt2) = (val_f64(&smt, &t1), val_f64(&smt, &t2));
    assert!(vt1 >= -1e-9 && vt2 - vt1 >= 5.0 - 1e-9 && vt2 <= 10.0 + 1e-9);

    let (va, vb, vd) = (val_f64(&smt, &a), val_f64(&smt, &b), val_f64(&smt, &d));
    assert!((va + vb + vd - 10.0).abs() < 1e-9 && va >= 2.0 - 1e-9 && vb >= 2.0 - 1e-9 && vd >= 2.0 - 1e-9);
}
