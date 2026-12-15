/-
  CrouzeixAttainment.lean
  Init-only Lean 4.36.0 formalization of the exact algebraic and order-theoretic
  theorems supporting:
    "Attainment of Crouzeix's Scalar and Completely Bounded Constants
     on Cornered and Unbounded Convex Domains"
  Author: Lluis Eriksson
  Zero external dependencies (Init-only), zero unproven placeholders or native_deciders,
  axioms strictly subset of {propext, Quot.sound} (zero Classical.choice).
-/

namespace CrouzeixAttainment

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hprod : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

/-- Exact discriminant square at the completely bounded wide-corner threshold
    alpha = 7*pi/20 (beta = 1 - 2*alpha/pi = 3/10):
    100 * (1 + 6*(3/10) + (3/10)^2) = 289 = 17^2. -/
theorem cb_threshold_exact_square :
    (100 : Int) + 180 + 9 = 17 * 17 := by
  decide

/-- Polynomial identity factoring the quadratic K^2 - (1 + beta) K - beta
    around K = 3/2 and beta = 3/10.
    Here K = a / b and beta = p / q with b > 0, q > 0. -/
theorem cb_quadratic_factor_identity (a b p q : Int) :
    4 * (q * a * a - (q + p) * a * b - p * b * b)
      = (2 * a - 3 * b) * (2 * q * a + (q - 2 * p) * b)
        + (3 * q - 10 * p) * b * b := by
  have hL :
      4 * (q * a * a - (q + p) * a * b - p * b * b)
        = 4 * (q * a * a) - 4 * (q * a * b) - 4 * (p * a * b) - 4 * (p * b * b) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_add]
    omega
  have hR1 :
      (2 * a - 3 * b) * (2 * q * a + (q - 2 * p) * b)
        = 4 * (q * a * a) + 2 * (q * a * b) - 4 * (p * a * b)
          - 6 * (q * a * b) - 3 * (q * b * b) + 6 * (p * b * b) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : 2 * a * (2 * q * a) = 4 * (q * a * a) := by
      have : 2 * a * (2 * q * a) = (2 * 2) * (q * a * a) := by ac_rfl
      exact this
    have t2 : 2 * a * (q * b) = 2 * (q * a * b) := by ac_rfl
    have t3 : 2 * a * (2 * p * b) = 4 * (p * a * b) := by
      have : 2 * a * (2 * p * b) = (2 * 2) * (p * a * b) := by ac_rfl
      exact this
    have t4 : 3 * b * (2 * q * a) = 6 * (q * a * b) := by
      have : 3 * b * (2 * q * a) = (3 * 2) * (q * a * b) := by ac_rfl
      exact this
    have t5 : 3 * b * (q * b) = 3 * (q * b * b) := by ac_rfl
    have t6 : 3 * b * (2 * p * b) = 6 * (p * b * b) := by
      have : 3 * b * (2 * p * b) = (3 * 2) * (p * b * b) := by ac_rfl
      exact this
    rw [t1, t2, t3, t4, t5, t6]
    omega
  have hR2 :
      (3 * q - 10 * p) * b * b = 3 * (q * b * b) - 10 * (p * b * b) := by
    rw [Int.sub_mul, Int.sub_mul]
    have u1 : 3 * q * b * b = 3 * (q * b * b) := by ac_rfl
    have u2 : 10 * p * b * b = 10 * (p * b * b) := by ac_rfl
    rw [u1, u2]
  rw [hL, hR1, hR2]
  omega

/-- Theorem 5(a)-(b) algebraic core:
    If beta = p / q < 3/10 (so q > 0, 10*p < 3*q) and K = a / b > 0
    satisfies K^2 <= (1 + beta) K + beta, then strictly K < 3/2 (i.e. 2*a < 3*b). -/
theorem cb_sector_bound_strict_below_three_halves
    (a b p q : Int)
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hbeta : 10 * p < 3 * q)
    (hquad : q * a * a ≤ (q + p) * a * b + p * b * b) :
    2 * a < 3 * b := by
  by_cases hge : 2 * a ≥ 3 * b
  · exfalso
    have hdiff_le : 4 * (q * a * a - (q + p) * a * b - p * b * b) ≤ 0 := by
      omega
    have hid := cb_quadratic_factor_identity a b p q
    have h1 : 0 ≤ 2 * a - 3 * b := by omega
    have hqa : 0 < q * a := Int.mul_pos hq ha
    have h2qa : 0 < 2 * q * a := by
      have : 2 * q * a = 2 * (q * a) := Int.mul_assoc 2 q a
      omega
    have hq2p : 0 < q - 2 * p := by omega
    have hq2pb : 0 < (q - 2 * p) * b := Int.mul_pos hq2p hb
    have h2 : 0 ≤ 2 * q * a + (q - 2 * p) * b := by omega
    have hprod1 : 0 ≤ (2 * a - 3 * b) * (2 * q * a + (q - 2 * p) * b) :=
      Int.mul_nonneg h1 h2
    have h3 : 0 < 3 * q - 10 * p := by omega
    have hbb : 0 < b * b := Int.mul_pos hb hb
    have hprod2 : 0 < (3 * q - 10 * p) * (b * b) := Int.mul_pos h3 hbb
    have hprod2' : 0 < (3 * q - 10 * p) * b * b := by
      rw [Int.mul_assoc]
      exact hprod2
    omega
  · omega

/-- Exact equality at the threshold beta = 3/10, K = 3/2. -/
theorem cb_sector_bound_exact_at_three_tenths
    (a b p q : Int)
    (hbeta : 10 * p = 3 * q)
    (hK : 2 * a = 3 * b) :
    q * a * a = (q + p) * a * b + p * b * b := by
  have hid := cb_quadratic_factor_identity a b p q
  have h1 : 2 * a - 3 * b = 0 := by omega
  have h2 : 3 * q - 10 * p = 0 := by omega
  rw [h1, h2] at hid
  simp at hid
  omega

/-- Converse for beta > 3/10: at K = 3/2 the quadratic is strictly negative,
    so the positive root K_cb(beta) exceeds 3/2. -/
theorem cb_sector_bound_exceeds_three_halves
    (b p q : Int)
    (hb : 0 < b)
    (hbeta : 10 * p > 3 * q) :
    q * (3 * b) * (3 * b) < (q + p) * (3 * b) * (2 * b) + p * (2 * b) * (2 * b) := by
  have h1 : (q + p) * (3 * b) * (2 * b) = 6 * (q * (b * b)) + 6 * (p * (b * b)) := by
    rw [Int.add_mul, Int.add_mul]
    have t1 : q * (3 * b) * (2 * b) = (3 * 2) * (q * (b * b)) := by ac_rfl
    have t2 : p * (3 * b) * (2 * b) = (3 * 2) * (p * (b * b)) := by ac_rfl
    rw [t1, t2]; rfl
  have h2 : p * (2 * b) * (2 * b) = 4 * (p * (b * b)) := by
    have : p * (2 * b) * (2 * b) = (2 * 2) * (p * (b * b)) := by ac_rfl
    exact this
  have h3 : q * (3 * b) * (3 * b) = 9 * (q * (b * b)) := by
    have : q * (3 * b) * (3 * b) = (3 * 3) * (q * (b * b)) := by ac_rfl
    exact this
  have h4 : (10 * p - 3 * q) * (b * b) = 10 * (p * (b * b)) - 3 * (q * (b * b)) := by
    rw [Int.sub_mul]
    have u1 : 10 * p * (b * b) = 10 * (p * (b * b)) := by ac_rfl
    have u2 : 3 * q * (b * b) = 3 * (q * (b * b)) := by ac_rfl
    rw [u1, u2]
  have hpos1 : 0 < 10 * p - 3 * q := by omega
  have hpos2 : 0 < b * b := Int.mul_pos hb hb
  have hpos : 0 < (10 * p - 3 * q) * (b * b) := Int.mul_pos hpos1 hpos2
  rw [h1, h2, h3]
  omega

/-- Exact rational enclosures for K_cb(pi/4) = (3 + sqrt(17))/4
    and K_cb(pi/3) = (2 + sqrt(7))/3, verified via exact integer squares. -/
theorem kcb_pi_4_enclosure :
    (4 * (1780776406 : Int) - 3 * 1000000000) ^ 2 < 17 * (1000000000 : Int) ^ 2
    ∧ 17 * (1000000000 : Int) ^ 2 < (4 * (1780776407 : Int) - 3 * 1000000000) ^ 2 := by
  decide

theorem kcb_pi_3_enclosure :
    (3 * (1548583770 : Int) - 2 * 1000000000) ^ 2 < 7 * (1000000000 : Int) ^ 2
    ∧ 7 * (1000000000 : Int) ^ 2 < (3 * (1548583771 : Int) - 2 * 1000000000) ^ 2 := by
  decide

/-- Theorem 2 (Paulsen condition-number strict drop):
    If t = tn / td > 1 and delta = dn / dd in (0, 1), then the perturbed matrix
    P_delta = (1 - delta) P + delta * ((1 + t)/2) I has strictly smaller
    condition-number upper bound t_delta = (2*t - delta*(t - 1)) / (2 + delta*(t - 1)) < t,
    and remains strictly > 1. -/
theorem paulsen_condition_strict_drop
    (tn td dn dd : Int)
    (htd : 0 < td) (ht : td < tn)
    (hdn : 0 < dn) (hdd : dn < dd) :
    let num := 2 * tn * dd - dn * (tn - td)
    let den := 2 * td * dd + dn * (tn - td)
    den < num ∧ num * td < tn * den := by
  dsimp only
  have hdiff : 0 < tn - td := by omega
  have hdd_dn : 0 < dd - dn := by omega
  have h1 : (2 * tn * dd - dn * (tn - td)) - (2 * td * dd + dn * (tn - td))
      = 2 * (tn - td) * (dd - dn) := by
    rw [Int.mul_sub 2 tn td, Int.sub_mul (2 * tn) (2 * td) (dd - dn),
        Int.mul_sub (2 * tn) dd dn, Int.mul_sub (2 * td) dd dn,
        Int.mul_sub dn tn td]
    have c1 : 2 * tn * dn = 2 * (dn * tn) := by ac_rfl
    have c2 : 2 * td * dn = 2 * (dn * td) := by ac_rfl
    rw [c1, c2]
    omega
  have hpos1 : 0 < 2 * (tn - td) * (dd - dn) := by
    have ha : 0 < 2 * (tn - td) := by omega
    exact Int.mul_pos ha hdd_dn
  have hden_lt_num : 2 * td * dd + dn * (tn - td) < 2 * tn * dd - dn * (tn - td) := by
    omega
  have h2 : tn * (2 * td * dd + dn * (tn - td)) - (2 * tn * dd - dn * (tn - td)) * td
      = dn * (tn - td) * (tn + td) := by
    rw [Int.mul_add tn, Int.sub_mul (2 * tn * dd), Int.mul_add (dn * (tn - td)) tn td]
    have c1 : tn * (2 * td * dd) = 2 * tn * dd * td := by ac_rfl
    have c2 : tn * (dn * (tn - td)) = dn * (tn - td) * tn := by ac_rfl
    rw [c1, c2]
    omega
  have hpos2 : 0 < dn * (tn - td) * (tn + td) := by
    have ha : 0 < dn * (tn - td) := Int.mul_pos hdn hdiff
    have hb : 0 < tn + td := by omega
    exact Int.mul_pos ha hb
  exact ⟨hden_lt_num, by omega⟩

/-- Lemma 3 / Theorem 1 & 3 (Sylvester decoupling margin):
    If 0 < c < C (as fractions cn/cd < Cn/Cd) and 0 <= m <= (C - c) / (3*C)
    (as mn/md), then (1 + m)^2 * c < C strictly. -/
theorem sylvester_decoupling_strict_margin
    (cn cd Cn Cd mn md : Int)
    (hcn : 0 < cn) (hcd : 0 < cd) (hCn : 0 < Cn) (hCd : 0 < Cd)
    (hmn : 0 ≤ mn) (hmd : 0 < md)
    (hcC : cn * Cd < Cn * cd)
    (hm : 3 * mn * Cn * cd ≤ md * (Cn * cd - cn * Cd)) :
    (md + mn) * (md + mn) * cn * Cd < md * md * Cn * cd := by
  have hgap : 0 < Cn * cd - cn * Cd := by omega
  have hCn_cd : 0 < Cn * cd := Int.mul_pos hCn hcd
  have hcn_Cd : 0 < cn * Cd := Int.mul_pos hcn hCd
  have hmn_le_md : mn ≤ md := by
    by_cases hgt : mn > md
    · exfalso
      have hpos3 : 0 < 3 * (Cn * cd) := by omega
      have h1 : md * (3 * (Cn * cd)) < mn * (3 * (Cn * cd)) :=
        Int.mul_lt_mul_of_pos_right hgt hpos3
      have h2 : md * (Cn * cd - cn * Cd) < md * (Cn * cd) := by
        have : Cn * cd - cn * Cd < Cn * cd := by omega
        exact Int.mul_lt_mul_of_pos_left this hmd
      have hpos_mC : 0 < md * (Cn * cd) := Int.mul_pos hmd hCn_cd
      have h_eq1 : mn * (3 * (Cn * cd)) = 3 * mn * Cn * cd := by ac_rfl
      have h_eq2 : md * (3 * (Cn * cd)) = 3 * (md * (Cn * cd)) := by ac_rfl
      omega
    · omega
  have hsq_le : (md + mn) * (md + mn) ≤ md * (md + 3 * mn) := by
    have hmn_sq : mn * mn ≤ md * mn := Int.mul_le_mul_of_nonneg_right hmn_le_md hmn
    have hexp1 : (md + mn) * (md + mn) = md * md + 2 * (md * mn) + mn * mn := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have : mn * md = md * mn := by ac_rfl
      omega
    have hexp2 : md * (md + 3 * mn) = md * md + 3 * (md * mn) := by
      rw [Int.mul_add]
      have : md * (3 * mn) = 3 * (md * mn) := by ac_rfl
      omega
    omega
  have hstep1 :
      (md + mn) * (md + mn) * (cn * Cd) ≤ md * (md + 3 * mn) * (cn * Cd) :=
    Int.mul_le_mul_of_nonneg_right hsq_le (Int.le_of_lt hcn_Cd)
  have hstep2 :
      (md + 3 * mn) * (Cn * cd) ≤ md * (2 * (Cn * cd) - cn * Cd) := by
    have hmul : 3 * mn * (Cn * cd) ≤ md * (Cn * cd - cn * Cd) := by
      have : 3 * mn * (Cn * cd) = 3 * mn * Cn * cd := by ac_rfl
      omega
    rw [Int.add_mul, Int.mul_sub]
    have h2 : md * (2 * (Cn * cd)) = 2 * (md * (Cn * cd)) := by ac_rfl
    have h3 : md * (Cn * cd - cn * Cd) = md * (Cn * cd) - md * (cn * Cd) :=
      Int.mul_sub md (Cn * cd) (cn * Cd)
    omega
  have hstep3 :
      md * (md + 3 * mn) * (cn * Cd) * (Cn * cd)
        ≤ md * md * (2 * (Cn * cd) - cn * Cd) * (cn * Cd) := by
    have hpos : 0 ≤ md * (cn * Cd) := Int.le_of_lt (Int.mul_pos hmd hcn_Cd)
    have hmul := Int.mul_le_mul_of_nonneg_left hstep2 hpos
    have hl : md * (cn * Cd) * ((md + 3 * mn) * (Cn * cd))
        = md * (md + 3 * mn) * (cn * Cd) * (Cn * cd) := by ac_rfl
    have hr : md * (cn * Cd) * (md * (2 * (Cn * cd) - cn * Cd))
        = md * md * (2 * (Cn * cd) - cn * Cd) * (cn * Cd) := by ac_rfl
    rw [hl, hr] at hmul
    exact hmul
  have hstrict_XY :
      (2 * (Cn * cd) - cn * Cd) * (cn * Cd) < (Cn * cd) * (Cn * cd) := by
    have hsq : 0 < (Cn * cd - cn * Cd) * (Cn * cd - cn * Cd) := Int.mul_pos hgap hgap
    have hid :
        (Cn * cd) * (Cn * cd) - (2 * (Cn * cd) - cn * Cd) * (cn * Cd)
          = (Cn * cd - cn * Cd) * (Cn * cd - cn * Cd) := by
      rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : cn * Cd * (Cn * cd) = Cn * cd * (cn * Cd) := by ac_rfl
      have c2 : 2 * (Cn * cd) * (cn * Cd) = 2 * (Cn * cd * (cn * Cd)) := by ac_rfl
      rw [c1, c2]
      omega
    omega
  have hmd2 : 0 < md * md := Int.mul_pos hmd hmd
  have hstep4 :
      md * md * ((2 * (Cn * cd) - cn * Cd) * (cn * Cd))
        < md * md * ((Cn * cd) * (Cn * cd)) :=
    Int.mul_lt_mul_of_pos_left hstrict_XY hmd2
  have hstep1' :
      (md + mn) * (md + mn) * (cn * Cd) * (Cn * cd)
        ≤ md * (md + 3 * mn) * (cn * Cd) * (Cn * cd) :=
    Int.mul_le_mul_of_nonneg_right hstep1 (Int.le_of_lt hCn_cd)
  have hstep4' :
      md * md * (2 * (Cn * cd) - cn * Cd) * (cn * Cd)
        < md * md * (Cn * cd) * (Cn * cd) := by
    rw [Int.mul_assoc (md * md), Int.mul_assoc (md * md)]
    exact hstep4
  have hcombined :
      ((md + mn) * (md + mn) * (cn * Cd)) * (Cn * cd)
        < (md * md * (Cn * cd)) * (Cn * cd) :=
    Int.lt_of_le_of_lt (Int.le_trans hstep1' hstep3) hstep4'
  have hfinal : (md + mn) * (md + mn) * (cn * Cd) < md * md * (Cn * cd) := by
    by_cases hge : (md + mn) * (md + mn) * (cn * Cd) ≥ md * md * (Cn * cd)
    · exfalso
      have hcontra := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hCn_cd)
      omega
    · omega
  have hl : (md + mn) * (md + mn) * cn * Cd = (md + mn) * (md + mn) * (cn * Cd) := by ac_rfl
  have hr : md * md * Cn * cd = md * md * (Cn * cd) := by ac_rfl
  rw [hl, hr]
  exact hfinal

/-- Theorem 4(b) Disk-Contact Lagrange identity (2x2 real core):
    If u^2 + w^2 <= R^2 * (x^2 + y^2) and (x*u + y*w)^2 = R^2 * (x^2 + y^2)^2,
    then x*w = y*u (collinearity / eigenvector forcing). -/
theorem disk_contact_collinearity
    (x y u w R : Int)
    (hnorm : u * u + w * w ≤ R * R * (x * x + y * y))
    (hcontact : (x * u + y * w) * (x * u + y * w)
        = R * R * (x * x + y * y) * (x * x + y * y)) :
    x * w = y * u := by
  have hlagrange :
      (x * x + y * y) * (u * u + w * w) - (x * u + y * w) * (x * u + y * w)
        = (x * w - y * u) * (x * w - y * u) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : x * x * (u * u) = x * u * (x * u) := by ac_rfl
    have t2 : y * y * (w * w) = y * w * (y * w) := by ac_rfl
    have t3 : x * x * (w * w) = x * w * (x * w) := by ac_rfl
    have t4 : y * y * (u * u) = y * u * (y * u) := by ac_rfl
    have t5 : x * u * (y * w) = x * w * (y * u) := by ac_rfl
    have t6 : y * w * (x * u) = x * w * (y * u) := by ac_rfl
    have t7 : y * u * (x * w) = x * w * (y * u) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7]
    omega
  have hxy : 0 ≤ x * x + y * y := by
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    omega
  have hle : (x * x + y * y) * (u * u + w * w)
      ≤ (x * x + y * y) * (R * R * (x * x + y * y)) :=
    Int.mul_le_mul_of_nonneg_left hnorm hxy
  have hcommR : (x * x + y * y) * (R * R * (x * x + y * y))
      = R * R * (x * x + y * y) * (x * x + y * y) := by ac_rfl
  have hsq_le : (x * w - y * u) * (x * w - y * u) ≤ 0 := by
    rw [← hlagrange, hcontact, ← hcommR]
    omega
  have hsq_ge : 0 ≤ (x * w - y * u) * (x * w - y * u) :=
    sq_nonneg (x * w - y * u)
  have hsq_eq : (x * w - y * u) * (x * w - y * u) = 0 := by omega
  rcases Int.mul_eq_zero.mp hsq_eq with h0 | h0 <;> omega

/-- Exact integer certificates for Theorem 4(b) (L_{pi/4} strict interiority:
    1/(2*sqrt(2)) < sqrt(2) - 1 <=> 8 < 9; and 2*s^2 > 2*s + 1 for s = 1414/1000)
    and Theorem 6 (Hadamard convex tail dominance 16/(5*pi) > 1 from pi < 355/113). -/
theorem lens_pi4_and_hadamard_certificates :
    (8 : Int) < 9
    ∧ 8 * 64 < 23 * 23
    ∧ 2 * (1414 : Int) * 1414 > 2 * 1414 * 1000 + 1000 * 1000
    ∧ 16 * (113 : Int) > 5 * 355
    ∧ 2 * (2 : Int) + 2 * 1 = 6 := by
  decide


/-- Theorem 5(c) exact 2x2 right-angle sector identity (Q_1 = e^{i*pi/4} S_{pi/4}):
    For all integers s >= d > 0 (representing s/d >= 1) and u >= 0 (representing u/d^2 >= 0):
    (1) (4*s^2 + u) * (4*d^2 + u) >= (4*s*d + u)^2, and
    (2) (16*s*d + u)^2 >= 32 * (4*d^2 + 4*s^2 + u) * d^2.
    These two polynomial squares imply C(S_{pi/4}, 2) = C_cb(S_{pi/4}, 2) = sqrt(2). -/
theorem quadrant_2x2_exact_algebraic_core
    (s d u : Int)
    (hd : 0 < d) (hs : d ≤ s) (hu : 0 ≤ u) :
    (4 * s * d + u) * (4 * s * d + u) ≤ (4 * s * s + u) * (4 * d * d + u)
    ∧ 32 * (4 * d * d + 4 * s * s + u) * (d * d) ≤ (16 * s * d + u) * (16 * s * d + u) := by
  have h1_id :
      (4 * s * s + u) * (4 * d * d + u) - (4 * s * d + u) * (4 * s * d + u)
        = 4 * ((s - d) * (s - d)) * u := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have t1 : 4 * s * s * (4 * d * d) = 4 * s * d * (4 * s * d) := by ac_rfl
    have t2 : 4 * s * s * u = 4 * (s * s) * u := by ac_rfl
    have t3 : u * (4 * d * d) = 4 * (d * d) * u := by ac_rfl
    have t4 : 4 * s * d * u = 4 * (s * d) * u := by ac_rfl
    have t5 : u * (4 * s * d) = 4 * (s * d) * u := by ac_rfl
    have t6 : 4 * (d * s) * u = 4 * (s * d) * u := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6]
    omega
  have h1_nonneg : 0 ≤ 4 * ((s - d) * (s - d)) * u := by
    have hsq : 0 ≤ (s - d) * (s - d) := sq_nonneg (s - d)
    have h4 : 0 ≤ 4 * ((s - d) * (s - d)) := by omega
    exact Int.mul_nonneg h4 hu
  have h2_id :
      (16 * s * d + u) * (16 * s * d + u) - 32 * (4 * d * d + 4 * s * s + u) * (d * d)
        = 128 * (d * d) * ((s - d) * (s + d)) + 32 * d * (s - d) * u + u * u := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have a1 : 16 * s * d * (16 * s * d) = 256 * (s * s * d * d) := by
      have : 16 * s * d * (16 * s * d) = (16 * 16) * (s * s * d * d) := by ac_rfl
      exact this
    have a2 : 16 * s * d * u = 16 * (s * d * u) := by ac_rfl
    have a3 : u * (16 * s * d) = 16 * (s * d * u) := by ac_rfl
    have a4 : 32 * (4 * d * d) * (d * d) = 128 * (d * d * d * d) := by
      have : 32 * (4 * d * d) * (d * d) = (32 * 4) * (d * d * d * d) := by ac_rfl
      exact this
    have a5 : 32 * (4 * s * s) * (d * d) = 128 * (s * s * d * d) := by
      have : 32 * (4 * s * s) * (d * d) = (32 * 4) * (s * s * d * d) := by ac_rfl
      exact this
    have a6 : 32 * u * (d * d) = 32 * (d * d * u) := by ac_rfl
    have a7 : 128 * (d * d) * (s * s) = 128 * (s * s * d * d) := by ac_rfl
    have a8 : 128 * (d * d) * (s * d) = 128 * (s * d * d * d) := by ac_rfl
    have a9 : 128 * (d * d) * (d * s) = 128 * (s * d * d * d) := by ac_rfl
    have a10 : 128 * (d * d) * (d * d) = 128 * (d * d * d * d) := by ac_rfl
    have a11 : 32 * d * s * u = 32 * (s * d * u) := by ac_rfl
    have a12 : 32 * d * d * u = 32 * (d * d * u) := by ac_rfl
    rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    omega
  have hsd : 0 ≤ s - d := by omega
  have hsp : 0 ≤ s + d := by omega
  have hdd : 0 ≤ d * d := sq_nonneg d
  have hp1 : 0 ≤ 128 * (d * d) * ((s - d) * (s + d)) := by
    have ha : 0 ≤ 128 * (d * d) := by omega
    have hb : 0 ≤ (s - d) * (s + d) := Int.mul_nonneg hsd hsp
    exact Int.mul_nonneg ha hb
  have hp2 : 0 ≤ 32 * d * (s - d) * u := by
    have ha : 0 ≤ 32 * d := by omega
    have hb : 0 ≤ 32 * d * (s - d) := Int.mul_nonneg ha hsd
    exact Int.mul_nonneg hb hu
  have hp3 : 0 ≤ u * u := sq_nonneg u
  exact ⟨by omega, by omega⟩

/-- Both sides of the rational separator 1/(2*sqrt(2)) < 23/64 < sqrt(2) - 1:
    512 < 529 and 87^2 = 7569 < 8192 = 2 * 64^2. -/
theorem lens_pi4_both_separator_bounds :
    8 * (64 : Int) < 23 * 23 ∧ (87 : Int) * 87 < 2 * 64 * 64 := by
  decide
end CrouzeixAttainment