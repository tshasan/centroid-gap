import IndexRecall.SphericalIVF
import IndexRecall.FlatScan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Per-query stopping in IVF search

This file formalizes sharp stopping criteria for IVF search:

* sound lower/upper bounds for L2 balls, inner-product balls, spherical caps,
  and Voronoi bisectors;
* instance optimality of safe prefix stopping against mean-preserving and
  Voronoi-preserving adversarial list realizations;
* the separation between a fixed `nprobe` and a per-query budget oracle, both
  for balanced spherical `k`-means lists and for unbalanced list sizes;
* the "price of certainty": every exact stopping rule must open every list on
  a family of instances, giving a sharp `(1 + sqrt N) / 2` factor over the
  per-query oracle at `N = k^2`.
-/

noncomputable section

open scoped InnerProductSpace

namespace IndexRecall.Stopping

/-- A point in `d`-dimensional Euclidean space. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Theorem A: safe stopping soundness -/

/-- The L2 ball around `c` of radius `ρ` cannot contain a point closer to `q`
than `‖q - c‖ - ρ`. -/
theorem l2_ball_lower_bound {d : ℕ} (q c x : Vec d) (ρ : ℝ)
    (h : ‖x - c‖ ≤ ρ) : ‖q - c‖ - ρ ≤ ‖q - x‖ := by
  have h1 : ‖q - c‖ ≤ ‖q - x‖ + ‖x - c‖ := by
    have h2 := norm_add_le (q - x) (x - c)
    have h3 : (q - x) + (x - c) = q - c := by abel
    rwa [h3] at h2
  linarith

/-- The inner product of `q` with any point of the L2 ball `B(c, ρ)` is at most
`⟪q, c⟫ + ‖q‖ ρ`. -/
theorem ip_ball_upper_bound {d : ℕ} (q c x : Vec d) (ρ : ℝ)
    (h : ‖x - c‖ ≤ ρ) : ⟪q, x⟫_ℝ ≤ ⟪q, c⟫_ℝ + ‖q‖ * ρ := by
  have hx : c + (x - c) = x := by abel
  have hdecomp : ⟪q, x⟫_ℝ = ⟪q, c⟫_ℝ + ⟪q, x - c⟫_ℝ := by
    conv_lhs => rw [← hx]
    rw [inner_add_right]
  rw [hdecomp]
  have hinner : ⟪q, x - c⟫_ℝ ≤ ‖q‖ * ‖x - c‖ := real_inner_le_norm q (x - c)
  have hmul : ‖q‖ * ‖x - c‖ ≤ ‖q‖ * ρ := mul_le_mul_of_nonneg_left h (norm_nonneg q)
  linarith

/-- The scalar inequality behind the spherical-cap bound:
for `-1 ≤ a ≤ u ≤ 1`, `a √(1 - u²) ≤ √(1 - a²) u`. -/
theorem sqrt_one_sub_sq_mul_le {a u : ℝ} (ha : -1 ≤ a) (hau : a ≤ u) (hu : u ≤ 1) :
    a * Real.sqrt (1 - u^2) ≤ Real.sqrt (1 - a^2) * u := by
  have ha1 : a ≤ 1 := le_trans hau hu
  have hum1 : -1 ≤ u := le_trans ha hau
  have hsa : 0 ≤ 1 - a^2 := by nlinarith
  have hsu : 0 ≤ 1 - u^2 := by nlinarith
  have hA : 0 ≤ Real.sqrt (1 - a^2) := Real.sqrt_nonneg _
  have hC : 0 ≤ Real.sqrt (1 - u^2) := Real.sqrt_nonneg _
  by_cases hu0 : 0 ≤ u
  · by_cases ha0 : 0 ≤ a
    · have hsq : (a * Real.sqrt (1 - u^2))^2 ≤ (Real.sqrt (1 - a^2) * u)^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hsu, Real.sq_sqrt hsa]
        have hle : a^2 ≤ u^2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hau) (by linarith : 0 ≤ u + a)]
        nlinarith
      exact (sq_le_sq₀ (mul_nonneg ha0 hC) (mul_nonneg hA hu0)).mp hsq
    · have ha0' : a < 0 := lt_of_not_ge ha0
      have hleft : a * Real.sqrt (1 - u^2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ha0'.le hC
      have hright : 0 ≤ Real.sqrt (1 - a^2) * u := mul_nonneg hA hu0
      linarith
  · have hu0' : u < 0 := lt_of_not_ge hu0
    have ha0' : a < 0 := lt_of_le_of_lt hau hu0'
    have hneg : 0 < -u := neg_pos.mpr hu0'
    have hnega : 0 < -a := neg_pos.mpr ha0'
    have hsq : (Real.sqrt (1 - a^2) * (-u))^2 ≤ ((-a) * Real.sqrt (1 - u^2))^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hsa, Real.sq_sqrt hsu]
      have hle : u^2 ≤ a^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hau) (by linarith : 0 ≤ -(u + a))]
      nlinarith
    have hineq : Real.sqrt (1 - a^2) * (-u) ≤ (-a) * Real.sqrt (1 - u^2) :=
      (sq_le_sq₀ (mul_nonneg hA hneg.le) (mul_nonneg hnega.le hC)).mp hsq
    nlinarith

/-- The purely scalar form of the spherical-cap bound:
`a t + √(1 - a²) √(1 - t²) ≤ a cosθ + √(1 - a²) √(1 - cosθ²)`
whenever `-1 ≤ a ≤ cosθ ≤ t ≤ 1`. -/
theorem spherical_cap_algebra {a t cθ : ℝ}
    (ha : -1 ≤ a) (hac : a ≤ cθ) (hct : cθ ≤ t) (ht : t ≤ 1) :
    a * t + Real.sqrt (1 - a^2) * Real.sqrt (1 - t^2) ≤
      a * cθ + Real.sqrt (1 - a^2) * Real.sqrt (1 - cθ^2) := by
  have ha1 : a ≤ 1 := le_trans hac (le_trans hct ht)
  have hcθ1 : cθ ≤ 1 := le_trans hct ht
  have hcθm1 : -1 ≤ cθ := le_trans ha hac
  have htm1 : -1 ≤ t := le_trans hcθm1 hct
  have hA : 0 ≤ Real.sqrt (1 - a^2) := Real.sqrt_nonneg _
  have hB : 0 ≤ Real.sqrt (1 - cθ^2) := Real.sqrt_nonneg _
  have hC : 0 ≤ Real.sqrt (1 - t^2) := Real.sqrt_nonneg _
  have h1 : a * Real.sqrt (1 - t^2) ≤ Real.sqrt (1 - a^2) * t :=
    sqrt_one_sub_sq_mul_le ha (le_trans hac hct) ht
  have h2 : a * Real.sqrt (1 - cθ^2) ≤ Real.sqrt (1 - a^2) * cθ :=
    sqrt_one_sub_sq_mul_le ha hac hcθ1
  have hsum : a * (Real.sqrt (1 - t^2) + Real.sqrt (1 - cθ^2)) ≤
      Real.sqrt (1 - a^2) * (t + cθ) := by linarith [h1, h2]
  by_cases hd : t = cθ
  · subst hd
    exact le_refl _
  · have hdpos : 0 < t - cθ := sub_pos.mpr (lt_of_le_of_ne hct (Ne.symm hd))
    by_cases hBC : Real.sqrt (1 - cθ^2) + Real.sqrt (1 - t^2) = 0
    · have hB0 : Real.sqrt (1 - cθ^2) = 0 := by linarith [hB, hC]
      have hC0 : Real.sqrt (1 - t^2) = 0 := by linarith [hB, hC]
      have hcθsq : cθ^2 = 1 := by
        have h := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - cθ^2)
        rw [hB0] at h
        nlinarith
      have htsq : t^2 = 1 := by
        have h := Real.sq_sqrt (by nlinarith : 0 ≤ 1 - t^2)
        rw [hC0] at h
        nlinarith
      have hcθ : cθ = -1 := by nlinarith
      have ht1 : t = 1 := by nlinarith
      have ha' : a = -1 := by linarith
      subst hcθ
      subst ht1
      subst ha'
      norm_num
    · have hBCpos : 0 < Real.sqrt (1 - cθ^2) + Real.sqrt (1 - t^2) :=
        lt_of_le_of_ne (by linarith [hB, hC]) (Ne.symm hBC)
      have hident : (Real.sqrt (1 - cθ^2) + Real.sqrt (1 - t^2)) *
          (Real.sqrt (1 - cθ^2) - Real.sqrt (1 - t^2)) = (t - cθ) * (t + cθ) := by
        have h1' : (Real.sqrt (1 - cθ^2))^2 = 1 - cθ^2 := Real.sq_sqrt (by nlinarith)
        have h2' : (Real.sqrt (1 - t^2))^2 = 1 - t^2 := Real.sq_sqrt (by nlinarith)
        nlinarith
      have hmul : a * (Real.sqrt (1 - t^2) + Real.sqrt (1 - cθ^2)) * (t - cθ) ≤
          Real.sqrt (1 - a^2) * (t + cθ) * (t - cθ) :=
        mul_le_mul_of_nonneg_right hsum hdpos.le
      have hmul' : a * (t - cθ) * (Real.sqrt (1 - cθ^2) + Real.sqrt (1 - t^2)) ≤
          Real.sqrt (1 - a^2) * (Real.sqrt (1 - cθ^2) - Real.sqrt (1 - t^2)) *
            (Real.sqrt (1 - cθ^2) + Real.sqrt (1 - t^2)) := by
        calc
          a * (t - cθ) * (Real.sqrt (1 - cθ^2) + Real.sqrt (1 - t^2))
              = a * (Real.sqrt (1 - t^2) + Real.sqrt (1 - cθ^2)) * (t - cθ) := by ring
          _ ≤ Real.sqrt (1 - a^2) * (t + cθ) * (t - cθ) := hmul
          _ = Real.sqrt (1 - a^2) * ((t - cθ) * (t + cθ)) := by ring
          _ = Real.sqrt (1 - a^2) * ((Real.sqrt (1 - cθ^2) + Real.sqrt (1 - t^2)) *
                (Real.sqrt (1 - cθ^2) - Real.sqrt (1 - t^2))) := by rw [hident]
          _ = Real.sqrt (1 - a^2) * (Real.sqrt (1 - cθ^2) - Real.sqrt (1 - t^2)) *
                (Real.sqrt (1 - cθ^2) + Real.sqrt (1 - t^2)) := by ring
      have hfinal : a * (t - cθ) ≤
          Real.sqrt (1 - a^2) * (Real.sqrt (1 - cθ^2) - Real.sqrt (1 - t^2)) :=
        (mul_le_mul_iff_of_pos_right hBCpos).mp hmul'
      nlinarith

/-- A point `x` on the unit sphere with `⟪x, c⟫ ≥ cos θ`, where `c` is a unit
vector, has inner product with a unit `q` bounded by the value at the cap
boundary.  This is the sharp spherical-cap certificate. -/
theorem spherical_cap_inner_bound {d : ℕ} (q c x : Vec d) (cθ : ℝ)
    (hq : ‖q‖ = 1) (hc : ‖c‖ = 1) (hx : ‖x‖ = 1)
    (hcap : cθ ≤ ⟪x, c⟫_ℝ) (hangle : ⟪q, c⟫_ℝ ≤ cθ) :
    ⟪q, x⟫_ℝ ≤ ⟪q, c⟫_ℝ * cθ +
      Real.sqrt (1 - ⟪q, c⟫_ℝ ^ 2) * Real.sqrt (1 - cθ ^ 2) := by
  set a : ℝ := ⟪q, c⟫_ℝ
  set t : ℝ := ⟪x, c⟫_ℝ
  have hca : |a| ≤ 1 := by
    have h := abs_real_inner_le_norm q c
    rw [hq, hc, mul_one] at h
    simpa [a] using h
  have hct : |t| ≤ 1 := by
    have h := abs_real_inner_le_norm x c
    rw [hx, hc, mul_one] at h
    simpa [t] using h
  have ha : -1 ≤ a := (abs_le.mp hca).1
  have ha1 : a ≤ 1 := (abs_le.mp hca).2
  have ht : t ≤ 1 := (abs_le.mp hct).2
  have ht1 : -1 ≤ t := (abs_le.mp hct).1
  have hac : a ≤ cθ := by simpa [a] using hangle
  have hctθ : cθ ≤ t := by simpa [t] using hcap
  have hcθ1 : cθ ≤ 1 := le_trans hctθ ht
  have hcθm1 : -1 ≤ cθ := le_trans ha hac
  let qp : Vec d := q - a • c
  let xp : Vec d := x - t • c
  have hq_decomp : q = qp + a • c := by simp only [qp]; abel
  have hx_decomp : x = xp + t • c := by simp only [xp]; abel
  have hqp_inner : ⟪qp, c⟫_ℝ = 0 := by
    simp only [qp]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hc]
    simp [a]
  have hxp_inner : ⟪c, xp⟫_ℝ = 0 := by
    simp only [xp]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hc]
    simp [t, real_inner_comm c x]
  have hinner : ⟪q, x⟫_ℝ = a * t + ⟪qp, xp⟫_ℝ := by
    conv_lhs => rw [hq_decomp, hx_decomp]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_left,
      hqp_inner, hxp_inner, real_inner_self_eq_norm_sq, hc]
    ring
  have hqp_norm_sq : ‖qp‖^2 = 1 - a^2 := by
    simp only [qp]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
    simp [a, hq, hc, sq_abs]
    ring
  have hxp_norm_sq : ‖xp‖^2 = 1 - t^2 := by
    simp only [xp]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
    simp [t, hx, hc, sq_abs]
    ring
  have hqp_norm_eq : ‖qp‖ = Real.sqrt (1 - a^2) := by
    rw [← Real.sqrt_sq (norm_nonneg qp), hqp_norm_sq]
  have hxp_norm_eq : ‖xp‖ = Real.sqrt (1 - t^2) := by
    rw [← Real.sqrt_sq (norm_nonneg xp), hxp_norm_sq]
  have hCS : ⟪qp, xp⟫_ℝ ≤ ‖qp‖ * ‖xp‖ := real_inner_le_norm qp xp
  have hbound : ⟪q, x⟫_ℝ ≤ a * t + Real.sqrt (1 - a^2) * Real.sqrt (1 - t^2) := by
    rw [hinner]
    calc
      a * t + ⟪qp, xp⟫_ℝ ≤ a * t + ‖qp‖ * ‖xp‖ := by linarith [hCS]
      _ = a * t + Real.sqrt (1 - a^2) * Real.sqrt (1 - t^2) := by
            rw [hqp_norm_eq, hxp_norm_eq]
  have halg := spherical_cap_algebra ha hac hctθ ht
  calc
    ⟪q, x⟫_ℝ ≤ a * t + Real.sqrt (1 - a^2) * Real.sqrt (1 - t^2) := hbound
    _ ≤ a * cθ + Real.sqrt (1 - a^2) * Real.sqrt (1 - cθ^2) := halg
    _ = ⟪q, c⟫_ℝ * cθ + Real.sqrt (1 - ⟪q, c⟫_ℝ ^ 2) * Real.sqrt (1 - cθ ^ 2) := by
          simp [a]

/-- Expansion underlying the Voronoi bisector bound. -/
theorem voronoi_identity {d : ℕ} (q ci cj x : Vec d) :
    ‖x - cj‖^2 - ‖x - ci‖^2 =
      (‖q - cj‖^2 - ‖q - ci‖^2) + 2 * ⟪x - q, ci - cj⟫_ℝ := by
  have h1 := norm_sub_sq_real x cj
  have h2 := norm_sub_sq_real x ci
  have h3 := norm_sub_sq_real q cj
  have h4 := norm_sub_sq_real q ci
  have hi : ⟪x, ci⟫_ℝ - ⟪x, cj⟫_ℝ = ⟪x, ci - cj⟫_ℝ := by rw [inner_sub_right]
  have hq : ⟪q, ci⟫_ℝ - ⟪q, cj⟫_ℝ = ⟪q, ci - cj⟫_ℝ := by rw [inner_sub_right]
  have hxi : ⟪x, ci - cj⟫_ℝ - ⟪q, ci - cj⟫_ℝ = ⟪x - q, ci - cj⟫_ℝ := by
    rw [inner_sub_left]
  rw [h1, h2, h3, h4]
  linarith

/-- If `x` is at least as close to `cj` as to `ci`, then the squared-distance
advantage of `cj` over `ci` at the query is at most twice the product of the
centre separation and the distance from the query to `x`. -/
theorem voronoi_bisector_lower_bound {d : ℕ} (q ci cj x : Vec d)
    (h : ‖x - cj‖ ≤ ‖x - ci‖) :
    ‖q - cj‖^2 - ‖q - ci‖^2 ≤ 2 * ‖cj - ci‖ * ‖q - x‖ := by
  have h0 : ‖x - cj‖^2 ≤ ‖x - ci‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  have hid := voronoi_identity q ci cj x
  have hdiff : ‖x - cj‖^2 - ‖x - ci‖^2 ≤ 0 := by linarith
  have hle : (‖q - cj‖^2 - ‖q - ci‖^2) + 2 * ⟪x - q, ci - cj⟫_ℝ ≤ 0 := by
    linarith
  have h2 : ‖q - cj‖^2 - ‖q - ci‖^2 ≤ 2 * ⟪q - x, ci - cj⟫_ℝ := by
    have hneg : ⟪x - q, ci - cj⟫_ℝ = -⟪q - x, ci - cj⟫_ℝ := by
      rw [show x - q = -(q - x) by abel, inner_neg_left]
    linarith
  have h3 : ⟪q - x, ci - cj⟫_ℝ ≤ ‖q - x‖ * ‖ci - cj‖ := real_inner_le_norm _ _
  have h4 : ‖ci - cj‖ = ‖cj - ci‖ := norm_sub_rev _ _
  nlinarith [norm_nonneg (q - x), norm_nonneg (cj - ci)]

/-- A list lies in the ball of radius `ρ j` around its centre `c j`. -/
def BallRadiusOK {d : ℕ} {k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) : Prop :=
  ∀ j t, ‖D j t - c j‖ ≤ ρ j

/-- Every list has exact mean `c j`. -/
def MeansOK {d : ℕ} {k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) : Prop :=
  ∀ i, (∑ t : Fin m, D i t) = (m : ℝ) • c i

/-- The public metadata used by a stopping rule: ball radii and exact means. -/
def MetadataConsistent {d : ℕ} {k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) : Prop :=
  BallRadiusOK D c ρ ∧ MeansOK D c

/-- The L2 lower bound on the distance from `q` to any point of list `j`. -/
def l2LowerBound {d : ℕ} {k : ℕ} (q : Vec d) (c : Fin k → Vec d)
    (ρ : Fin k → ℝ) (j : Fin k) : ℝ :=
  ‖q - c j‖ - ρ j

/-- The inner-product upper bound on the score of any point of list `j`. -/
def ipUpperBound {d : ℕ} {k : ℕ} (q : Vec d) (c : Fin k → Vec d)
    (ρ : Fin k → ℝ) (j : Fin k) : ℝ :=
  ⟪q, c j⟫_ℝ + ‖q‖ * ρ j

/-- Points of the whole database whose distance to `q` is below `τ`. -/
def betterPoints {d k m : ℕ} (D : Fin k → Fin m → Vec d) (q : Vec d) (τ : ℝ) :
    Finset (Fin k × Fin m) :=
  Finset.univ.filter fun p => ‖q - D p.1 p.2‖ < τ

/-- Points of the opened lists whose distance to `q` is below `τ`. -/
def betterOpened {d k m : ℕ} (D : Fin k → Fin m → Vec d) (q : Vec d)
    (S : Finset (Fin k)) (τ : ℝ) : Finset (Fin k × Fin m) :=
  Finset.univ.filter fun p => p.1 ∈ S ∧ ‖q - D p.1 p.2‖ < τ

/-- If an opened point is best among opened lists, and every unopened list has
an L2 lower bound at least its distance, then that point is a global nearest
neighbor. -/
theorem safe_stop_exact_top1 {d k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) (q y : Vec d) (S : Finset (Fin k))
    (hball : BallRadiusOK D c ρ)
    (hbest : ∀ j ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D j t‖)
    (hsep : ∀ j ∉ S, ‖q - y‖ ≤ l2LowerBound q c ρ j) :
    ∀ j t, ‖q - y‖ ≤ ‖q - D j t‖ := by
  intro j t
  by_cases hj : j ∈ S
  · exact hbest j hj t
  · have hb := l2_ball_lower_bound q (c j) (D j t) (ρ j) (hball j t)
    have hs := hsep j hj
    exact hs.trans hb

/-- Prefix stopping soundness for top-`k`: no unopened point can lie strictly
closer than `τ` when every unopened list's L2 lower bound is at least `τ`.
Thus the global set of points better than `τ` is exactly the opened one. -/
theorem safe_stop_exact_topk {d k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) (q : Vec d) (S : Finset (Fin k)) (τ : ℝ)
    (hball : BallRadiusOK D c ρ)
    (hsep : ∀ j ∉ S, τ ≤ l2LowerBound q c ρ j) :
    betterPoints D q τ = betterOpened D q S τ := by
  ext p
  simp only [betterPoints, betterOpened, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    by_contra hnot
    have hpS : p.1 ∉ S := fun hS => hnot ⟨hS, hp⟩
    have hb := l2_ball_lower_bound q (c p.1) (D p.1 p.2) (ρ p.1) (hball p.1 p.2)
    have hs := hsep p.1 hpS
    simp only [l2LowerBound] at hs
    linarith
  · intro hp
    exact hp.2

/-- Points of the whole database whose inner product with `q` exceeds `τ`. -/
def ipBetterPoints {d k m : ℕ} (D : Fin k → Fin m → Vec d) (q : Vec d) (τ : ℝ) :
    Finset (Fin k × Fin m) :=
  Finset.univ.filter fun p => τ < ⟪q, D p.1 p.2⟫_ℝ

/-- Points of the opened lists whose inner product with `q` exceeds `τ`. -/
def ipBetterOpened {d k m : ℕ} (D : Fin k → Fin m → Vec d) (q : Vec d)
    (S : Finset (Fin k)) (τ : ℝ) : Finset (Fin k × Fin m) :=
  Finset.univ.filter fun p => p.1 ∈ S ∧ τ < ⟪q, D p.1 p.2⟫_ℝ

/-- Inner-product analogue of `safe_stop_exact_top1`. -/
theorem safe_stop_ip_top1 {d k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) (q y : Vec d) (S : Finset (Fin k))
    (hball : BallRadiusOK D c ρ)
    (hbest : ∀ j ∈ S, ∀ t, ⟪q, D j t⟫_ℝ ≤ ⟪q, y⟫_ℝ)
    (hsep : ∀ j ∉ S, ipUpperBound q c ρ j ≤ ⟪q, y⟫_ℝ) :
    ∀ j t, ⟪q, D j t⟫_ℝ ≤ ⟪q, y⟫_ℝ := by
  intro j t
  by_cases hj : j ∈ S
  · exact hbest j hj t
  · have hb := ip_ball_upper_bound q (c j) (D j t) (ρ j) (hball j t)
    have hs := hsep j hj
    exact hb.trans hs

/-- Inner-product analogue of `safe_stop_exact_topk`. -/
theorem safe_stop_ip_topk {d k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) (q : Vec d) (S : Finset (Fin k)) (τ : ℝ)
    (hball : BallRadiusOK D c ρ)
    (hsep : ∀ j ∉ S, ipUpperBound q c ρ j ≤ τ) :
    ipBetterPoints D q τ = ipBetterOpened D q S τ := by
  ext p
  simp only [ipBetterPoints, ipBetterOpened, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hp
    by_contra hnot
    have hpS : p.1 ∉ S := fun hS => hnot ⟨hS, hp⟩
    have hb := ip_ball_upper_bound q (c p.1) (D p.1 p.2) (ρ p.1) (hball p.1 p.2)
    have hs := hsep p.1 hpS
    simp only [ipUpperBound] at hs
    linarith
  · intro hp
    exact hp.2


/-! ## Theorem B: instance optimality of safe prefix stopping -/

/-- If every other centre is at least `2 r_in` away from `c j`, then the ball
`B(c j, r_in)` is contained in the Voronoi cell of `c j`. -/
theorem mem_voronoi_of_inscribed_ball {d k : ℕ} (c : Fin k → Vec d) (j : Fin k)
    (r_in : ℝ) (hsep : ∀ i ≠ j, 2 * r_in ≤ ‖c i - c j‖) (x : Vec d)
    (hx : ‖x - c j‖ ≤ r_in) : ∀ i, ‖x - c j‖ ≤ ‖x - c i‖ := by
  intro i
  by_cases hi : i = j
  · simp [hi]
  · have htri : ‖c i - c j‖ ≤ ‖c i - x‖ + ‖x - c j‖ := by
      have h2 := norm_add_le (c i - x) (x - c j)
      have h3 : (c i - x) + (x - c j) = c i - c j := by abel
      rwa [h3] at h2
    have hxle : ‖c i - x‖ = ‖x - c i‖ := norm_sub_rev _ _
    have hsep' := hsep i hi
    linarith

/-- The mean-preserving list with a prescribed point at index `0`.  All other
points are reflected copies of the displacement from the mean. -/
def meanPointList {d m : ℕ} [NeZero m] (c x : Vec d) : Fin m → Vec d :=
  fun t => if t = 0 then x else c - (((m : ℝ) - 1)⁻¹) • (x - c)

@[simp] theorem meanPointList_zero {d m : ℕ} [NeZero m] (c x : Vec d) :
    meanPointList (m := m) c x (0 : Fin m) = x := by
  simp [meanPointList]

theorem meanPointList_of_ne {d m : ℕ} [NeZero m] (c x : Vec d) {t : Fin m}
    (ht : t ≠ 0) : meanPointList c x t = c - (((m : ℝ) - 1)⁻¹) • (x - c) := by
  simp [meanPointList, ht]

/-- The constructed list has the prescribed mean exactly. -/
theorem meanPointList_sum {d m : ℕ} [NeZero m] (c x : Vec d) (hm : 2 ≤ m) :
    (∑ t : Fin m, meanPointList (m := m) c x t) = (m : ℝ) • c := by
  classical
  let v : Vec d := c - (((m : ℝ) - 1)⁻¹) • (x - c)
  have hmR1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmR : ((m : ℝ) - 1) ≠ 0 := by linarith
  have hcard : (Finset.univ.erase (0 : Fin m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_erase : (∑ t ∈ Finset.univ.erase (0 : Fin m), meanPointList (m := m) c x t) =
      ((m - 1 : ℕ) : ℝ) • v := by
    calc
      (∑ t ∈ Finset.univ.erase (0 : Fin m), meanPointList (m := m) c x t)
          = ∑ _t ∈ Finset.univ.erase (0 : Fin m), v := by
            apply Finset.sum_congr rfl
            intro t ht
            simp [meanPointList, (Finset.mem_erase.mp ht).1, v]
      _ = ((m - 1 : ℕ) : ℝ) • v := by
            rw [Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul ℝ]
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
  rw [← Finset.add_sum_erase (Finset.univ) (meanPointList (m := m) c x)
    (Finset.mem_univ (0 : Fin m))]
  simp only [meanPointList_zero, hsum_erase, hcast]
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hmR, one_smul]
  module

/-- Every point of the constructed list lies in the ball of radius `ρ`. -/
theorem meanPointList_radius {d m : ℕ} [NeZero m] (c x : Vec d) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hx : ‖x - c‖ ≤ ρ) (hm : 2 ≤ m) :
    ∀ t : Fin m, ‖meanPointList (m := m) c x t - c‖ ≤ ρ := by
  intro t
  by_cases ht : t = 0
  · simp [meanPointList, ht, hx]
  · have hmR1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hcoef_nonneg : 0 ≤ ((m : ℝ) - 1)⁻¹ := by
      exact inv_nonneg.mpr (by linarith)
    have hcoef_le : ((m : ℝ) - 1)⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      linarith
    have hL : meanPointList (m := m) c x t = c - (((m : ℝ) - 1)⁻¹) • (x - c) :=
      meanPointList_of_ne c x ht
    have hv : meanPointList (m := m) c x t - c = -(((m : ℝ) - 1)⁻¹ • (x - c)) := by
      rw [hL]
      abel
    calc
      ‖meanPointList (m := m) c x t - c‖ = ((m : ℝ) - 1)⁻¹ * ‖x - c‖ := by
        rw [hv, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef_nonneg]
      _ ≤ ((m : ℝ) - 1)⁻¹ * ρ := mul_le_mul_of_nonneg_left hx hcoef_nonneg
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right hcoef_le hρ
      _ = ρ := one_mul ρ

/-- Mean-preserving adversary realization: any prescribed point in the ball
can be placed in a list of size `m ≥ 2` whose exact mean is `c` and whose
points stay in the same ball. -/
theorem exists_list_with_mean_and_point {d m : ℕ} [NeZero m] (c x : Vec d) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hx : ‖x - c‖ ≤ ρ) (hm : 2 ≤ m) :
    ∃ L : Fin m → Vec d,
      L (0 : Fin m) = x ∧ (∑ t : Fin m, L t = (m : ℝ) • c) ∧
        ∀ t : Fin m, ‖L t - c‖ ≤ ρ :=
  ⟨meanPointList (m := m) c x, meanPointList_zero c x, meanPointList_sum c x hm,
    meanPointList_radius c x ρ hρ hx hm⟩

/-- If a prescribed point lies in the Voronoi cell of `c j`, the mean-preserving
list keeps every point in that cell, provided its radius is small enough. -/
theorem meanPointList_mem_voronoi {d k m : ℕ} [NeZero m] (c : Fin k → Vec d)
    (j : Fin k) (r_in ρ : ℝ) (hsep : ∀ i ≠ j, 2 * r_in ≤ ‖c i - c j‖)
    (hm : 2 ≤ m) (hρr : ρ ≤ ((m : ℝ) - 1) * r_in) (x : Vec d)
    (hxball : ‖x - c j‖ ≤ ρ) (hxV : ∀ i, ‖x - c j‖ ≤ ‖x - c i‖) :
    ∀ t i, ‖meanPointList (m := m) (c j) x t - c j‖ ≤
      ‖meanPointList (m := m) (c j) x t - c i‖ := by
  intro t i
  by_cases ht : t = 0
  · simpa [meanPointList, ht] using hxV i
  · have hmR2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmpos : 0 < (m : ℝ) - 1 := by linarith
    have hcoef_nonneg : 0 ≤ ((m : ℝ) - 1)⁻¹ := inv_nonneg.mpr hmpos.le
    have hL : meanPointList (m := m) (c j) x t =
        c j - (((m : ℝ) - 1)⁻¹) • (x - c j) :=
      meanPointList_of_ne (c j) x ht
    have hv : meanPointList (m := m) (c j) x t - c j =
        -(((m : ℝ) - 1)⁻¹ • (x - c j)) := by
      rw [hL]
      abel
    have hdist : ‖meanPointList (m := m) (c j) x t - c j‖ = ((m : ℝ) - 1)⁻¹ * ‖x - c j‖ := by
      rw [hv, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef_nonneg]
    have hmul : ((m : ℝ) - 1)⁻¹ * ‖x - c j‖ ≤ r_in := by
      calc
        ((m : ℝ) - 1)⁻¹ * ‖x - c j‖ ≤ ((m : ℝ) - 1)⁻¹ * ρ :=
          mul_le_mul_of_nonneg_left hxball hcoef_nonneg
        _ ≤ ((m : ℝ) - 1)⁻¹ * (((m : ℝ) - 1) * r_in) :=
          mul_le_mul_of_nonneg_left hρr hcoef_nonneg
        _ = r_in := by field_simp [hmpos.ne']
    have hxineq : ‖meanPointList (m := m) (c j) x t - c j‖ ≤ r_in := by
      rw [hdist]
      exact hmul
    exact mem_voronoi_of_inscribed_ball c j r_in hsep _ hxineq i

/-- Mean- and ball-consistent lists, with every point belonging to its own
Voronoi cell. -/
def VoronoiListsConsistent {d k m : ℕ} (D : Fin k → Fin m → Vec d) (c : Fin k → Vec d) :
    Prop :=
  ∀ i t i', ‖D i t - c i‖ ≤ ‖D i t - c i'‖

/-- Two databases agree on all opened lists. -/
def AgreeOnOpened {d k m : ℕ} (D D' : Fin k → Fin m → Vec d) (S : Finset (Fin k)) :
    Prop :=
  ∀ j ∈ S, ∀ t, D j t = D' j t

/-- The opened lists contain a global nearest neighbor. -/
def PrefixExact {d k m : ℕ} (q : Vec d) (D : Fin k → Fin m → Vec d)
    (S : Finset (Fin k)) : Prop :=
  ∃ i ∈ S, ∃ t, ∀ j' t', ‖q - D i t‖ ≤ ‖q - D j' t'‖

/-- Ball radii, exact means, and Voronoi membership. -/
def VoronoiMetadataConsistent {d : ℕ} {k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) : Prop :=
  BallRadiusOK D c ρ ∧ MeansOK D c ∧ VoronoiListsConsistent D c

/-- Voronoi metadata together with pairwise distinct points. -/
def DistinctVoronoiMetadataConsistent {d : ℕ} {k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) : Prop :=
  Function.Injective (fun p : Fin k × Fin m => D p.1 p.2) ∧
    VoronoiMetadataConsistent D c ρ

/-- A stopping rule that is only required to be exact on databases with the
advertised ball radii and exact means. -/
structure MetadataRule {d k m : ℕ} (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ) where
  stop : (Fin k → Fin m → Vec d) → Finset (Fin k) → Prop
  agree : ∀ D D' S, MetadataConsistent D c ρ → MetadataConsistent D' c ρ →
    stop D S → AgreeOnOpened D D' S → stop D' S
  exactness : ∀ D S, MetadataConsistent D c ρ → stop D S → PrefixExact q D S

/-- A stopping rule that additionally knows ball radii, exact means, and
Voronoi membership, so it is only required to be exact on such databases. -/
structure VoronoiMetadataRule {d k m : ℕ} (q : Vec d) (c : Fin k → Vec d)
    (ρ : Fin k → ℝ) where
  stop : (Fin k → Fin m → Vec d) → Finset (Fin k) → Prop
  agree : ∀ D D' S, VoronoiMetadataConsistent D c ρ → VoronoiMetadataConsistent D' c ρ →
    stop D S → AgreeOnOpened D D' S → stop D' S
  exactness : ∀ D S, VoronoiMetadataConsistent D c ρ → stop D S → PrefixExact q D S

/-- A Voronoi-metadata rule that is only required to be exact on databases
whose `k * m` points are all pairwise distinct. -/
structure DistinctVoronoiMetadataRule {d k m : ℕ} (q : Vec d) (c : Fin k → Vec d)
    (ρ : Fin k → ℝ) where
  stop : (Fin k → Fin m → Vec d) → Finset (Fin k) → Prop
  agree : ∀ D D' S, DistinctVoronoiMetadataConsistent D c ρ →
    DistinctVoronoiMetadataConsistent D' c ρ → stop D S → AgreeOnOpened D D' S → stop D' S
  exactness : ∀ D S, DistinctVoronoiMetadataConsistent D c ρ → stop D S → PrefixExact q D S

/-- Replace one list by an arbitrary new list. -/
def replaceList {d k m : ℕ} (D : Fin k → Fin m → Vec d) (j : Fin k)
    (L : Fin m → Vec d) : Fin k → Fin m → Vec d :=
  fun i t => if i = j then L t else D i t

theorem replaceList_self {d k m : ℕ} (D : Fin k → Fin m → Vec d) (j : Fin k)
    (L : Fin m → Vec d) (t : Fin m) : replaceList D j L j t = L t := by
  simp [replaceList]

theorem replaceList_of_ne {d k m : ℕ} (D : Fin k → Fin m → Vec d) {j i : Fin k}
    (L : Fin m → Vec d) (hi : i ≠ j) (t : Fin m) : replaceList D j L i t = D i t := by
  simp [replaceList, hi]

theorem agreeOnOpened_replaceList {d k m : ℕ} (D : Fin k → Fin m → Vec d) {j : Fin k}
    (L : Fin m → Vec d) {S : Finset (Fin k)} (hj : j ∉ S) :
    AgreeOnOpened D (replaceList D j L) S := by
  intro i hiS t
  have hij : i ≠ j := fun h => hj (h ▸ hiS)
  rw [replaceList_of_ne D L hij t]

/-- No exact prefix rule can stop before the safe L2 prefix: if an unopened
list has a point (inside its ball) that strictly beats the best opened point,
then an exact rule that stops on the opened prefix would also stop on the
adversarially modified database, where that point is the unique answer. -/
theorem safe_prefix_stop_instance_optimal {d k m : ℕ} [NeZero m]
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (R : MetadataRule (d := d) (k := k) (m := m) q c ρ)
    (D : Fin k → Fin m → Vec d)
    (S : Finset (Fin k)) (j : Fin k) (y x : Vec d)
    (hstop : R.stop D S) (hj : j ∉ S)
    (hball : BallRadiusOK D c ρ) (hmean : MeansOK D c)
    (hρ : 0 ≤ ρ j) (hm : 2 ≤ m)
    (_hy : ∃ i ∈ S, ∃ t, D i t = y)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hxball : ‖x - c j‖ ≤ ρ j) (hxlt : ‖q - x‖ < ‖q - y‖) :
    False := by
  classical
  let L : Fin m → Vec d := meanPointList (c j) x
  let D' : Fin k → Fin m → Vec d := replaceList D j L
  have hD'_self : ∀ t, D' j t = L t := by
    intro t
    dsimp only [D']
    exact replaceList_self D j L t
  have hD'_ne : ∀ i ≠ j, ∀ t, D' i t = D i t := by
    intro i hi t
    dsimp only [D']
    exact replaceList_of_ne D L hi t
  have hmeta : MetadataConsistent D c ρ := ⟨hball, hmean⟩
  have hmeta' : MetadataConsistent D' c ρ := by
    refine ⟨?_, ?_⟩
    · intro i t
      by_cases hij : i = j
      · rw [hij]
        rw [hD'_self]
        dsimp only [L]
        exact meanPointList_radius (c j) x (ρ j) hρ hxball hm t
      · rw [hD'_ne i hij t]
        exact hball i t
    · intro i
      by_cases hij : i = j
      · rw [hij]
        rw [show (∑ t, D' j t) = ∑ t, L t by
          apply Finset.sum_congr rfl
          intro t _
          rw [hD'_self]]
        dsimp only [L]
        exact meanPointList_sum (c j) x hm
      · rw [show (∑ t, D' i t) = ∑ t, D i t by
          apply Finset.sum_congr rfl
          intro t _
          rw [hD'_ne i hij t]]
        exact hmean i
  have hstop' : R.stop D' S :=
    R.agree D D' S hmeta hmeta' hstop (agreeOnOpened_replaceList D L hj)
  obtain ⟨i, hiS, t, hmin⟩ := R.exactness D' S hmeta' hstop'
  have hij : i ≠ j := fun h => hj (h ▸ hiS)
  have hDi : D' i t = D i t := hD'_ne i hij t
  have hDj0 : D' j (0 : Fin m) = x := by
    rw [hD'_self]
    dsimp only [L]
    exact meanPointList_zero (m := m) (c j) x
  have h1 : ‖q - y‖ ≤ ‖q - x‖ := by
    have hb := hbest i hiS t
    have hm' : ‖q - D i t‖ ≤ ‖q - x‖ := by
      have h0 := hmin j (0 : Fin m)
      rwa [hDi, hDj0] at h0
    exact hb.trans hm'
  linarith

/-- Voronoi-aware version: even a rule that knows all points lie in their own
Voronoi cells cannot stop when an unopened list contains a Voronoi-cell point
inside its ball that strictly beats the best opened point. -/
theorem voronoi_safe_prefix_stop_instance_optimal {d k m : ℕ} [NeZero m]
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (R : VoronoiMetadataRule (d := d) (k := k) (m := m) q c ρ)
    (D : Fin k → Fin m → Vec d)
    (S : Finset (Fin k)) (j : Fin k) (y x : Vec d) (r_in : ℝ)
    (hstop : R.stop D S) (hj : j ∉ S)
    (hball : BallRadiusOK D c ρ) (hmean : MeansOK D c)
    (hcons : VoronoiListsConsistent D c)
    (hsep : ∀ i ≠ j, 2 * r_in ≤ ‖c i - c j‖)
    (hρ : 0 ≤ ρ j) (hm : 2 ≤ m) (hρr : ρ j ≤ ((m : ℝ) - 1) * r_in)
    (_hy : ∃ i ∈ S, ∃ t, D i t = y)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hxball : ‖x - c j‖ ≤ ρ j) (hxV : ∀ i, ‖x - c j‖ ≤ ‖x - c i‖)
    (hxlt : ‖q - x‖ < ‖q - y‖) :
    False := by
  classical
  let L : Fin m → Vec d := meanPointList (c j) x
  let D' : Fin k → Fin m → Vec d := replaceList D j L
  have hD'_self : ∀ t, D' j t = L t := by
    intro t
    dsimp only [D']
    exact replaceList_self D j L t
  have hD'_ne : ∀ i ≠ j, ∀ t, D' i t = D i t := by
    intro i hi t
    dsimp only [D']
    exact replaceList_of_ne D L hi t
  have hmeta : VoronoiMetadataConsistent D c ρ := ⟨hball, hmean, hcons⟩
  have hmeta' : VoronoiMetadataConsistent D' c ρ := by
    refine ⟨?_, ?_, ?_⟩
    · intro i t
      by_cases hij : i = j
      · rw [hij]
        rw [hD'_self]
        dsimp only [L]
        exact meanPointList_radius (c j) x (ρ j) hρ hxball hm t
      · rw [hD'_ne i hij t]
        exact hball i t
    · intro i
      by_cases hij : i = j
      · rw [hij]
        rw [show (∑ t, D' j t) = ∑ t, L t by
          apply Finset.sum_congr rfl
          intro t _
          rw [hD'_self]]
        dsimp only [L]
        exact meanPointList_sum (c j) x hm
      · rw [show (∑ t, D' i t) = ∑ t, D i t by
          apply Finset.sum_congr rfl
          intro t _
          rw [hD'_ne i hij t]]
        exact hmean i
    · intro i t i'
      by_cases hij : i = j
      · rw [hij]
        rw [hD'_self]
        dsimp only [L]
        exact meanPointList_mem_voronoi c j r_in (ρ j) hsep hm hρr x hxball hxV t i'
      · rw [hD'_ne i hij t]
        exact hcons i t i'
  have hstop' : R.stop D' S :=
    R.agree D D' S hmeta hmeta' hstop (agreeOnOpened_replaceList D L hj)
  obtain ⟨i, hiS, t, hmin⟩ := R.exactness D' S hmeta' hstop'
  have hij : i ≠ j := fun h => hj (h ▸ hiS)
  have hDi : D' i t = D i t := hD'_ne i hij t
  have hDj0 : D' j (0 : Fin m) = x := by
    rw [hD'_self]
    dsimp only [L]
    exact meanPointList_zero (m := m) (c j) x
  have h1 : ‖q - y‖ ≤ ‖q - x‖ := by
    have hb := hbest i hiS t
    have hm' : ‖q - D i t‖ ≤ ‖q - x‖ := by
      have h0 := hmin j (0 : Fin m)
      rwa [hDi, hDj0] at h0
    exact hb.trans hm'
  linarith


/-! ## Theorem C: fixed probe budget versus a per-query oracle -/

/-- Total work of a fixed `nprobe = k` rule on `a` easy and `b` hard queries:
`k` centroid scores and the full `k * k` point scans per query. -/
def balancedFixedWork (k a b : ℕ) : ℕ := (a + b) * (k + k * k)

/-- Total work of a per-query oracle at full recall: `a` rank-1 probes and `b`
full scans. -/
def balancedOracleWork (k a b : ℕ) : ℕ := a * (k + k) + b * (k + k * k)

/-- Closed-form work ratio for balanced lists of size `k`. -/
def balancedRatio (k a b : ℕ) : ℝ :=
  (((a : ℝ) + (b : ℝ)) * ((k : ℝ) + 1)) /
    (2 * (a : ℝ) + (b : ℝ) * ((k : ℝ) + 1))

/-- The work ratio of the balanced family is the displayed closed form. -/
theorem balanced_ratio_eq (k a b : ℕ) (hk : 2 ≤ k) (hb : 1 ≤ b) :
    (balancedFixedWork k a b : ℝ) / (balancedOracleWork k a b : ℝ) =
      balancedRatio k a b := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hden1 : ((balancedOracleWork k a b : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < balancedOracleWork k a b := by
      unfold balancedOracleWork
      positivity
    exact_mod_cast hpos.ne'
  have hden2 : 2 * (a : ℝ) + (b : ℝ) * ((k : ℝ) + 1) ≠ 0 := by
    positivity
  rw [balancedRatio]
  field_simp [hden1, hden2]
  unfold balancedFixedWork balancedOracleWork
  push_cast
  ring

/-- The balanced ratio tends to `(k + 1) / 2`, with an explicit threshold. -/
theorem balanced_separation_eps (k b : ℕ) (hk : 2 ≤ k) (hb : 1 ≤ b) :
    ∀ ε > 0, ∃ a₀ : ℕ, ∀ a, a₀ ≤ a →
      ((k : ℝ) + 1) / 2 - ε < balancedRatio k a b := by
  intro ε hε
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set C : ℝ := ((k : ℝ) + 1) / 2 with hC
  have hCpos : 0 < C := by positivity
  have hCgt1 : 1 < C := by rw [hC]; linarith
  have hbCpos : 0 < (b : ℝ) * C := mul_pos (by linarith) hCpos
  have hCminus : 0 ≤ C - 1 := by linarith
  have hb_nonneg : 0 ≤ (b : ℝ) := by positivity
  have hnum_nonneg : 0 ≤ C * ((b : ℝ) * (C - 1)) :=
    mul_nonneg hCpos.le (mul_nonneg hb_nonneg hCminus)
  obtain ⟨a₀, ha₀⟩ := exists_nat_gt (C * ((b : ℝ) * (C - 1)) / ε)
  refine ⟨a₀, fun a ha => ?_⟩
  have haR : (a₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_large : C * ((b : ℝ) * (C - 1)) / ε < (a : ℝ) := lt_of_lt_of_le ha₀ haR
  have hden : 0 < (a : ℝ) + (b : ℝ) * C := by positivity
  have hratio : balancedRatio k a b = C * ((a : ℝ) + (b : ℝ)) / ((a : ℝ) + (b : ℝ) * C) := by
    rw [balancedRatio, hC]
    field_simp
  have hdiff : C - balancedRatio k a b =
      C * ((b : ℝ) * (C - 1)) / ((a : ℝ) + (b : ℝ) * C) := by
    rw [hratio]
    field_simp [hden.ne']
    ring
  have hsmall : C * ((b : ℝ) * (C - 1)) / ((a : ℝ) + (b : ℝ) * C) < ε := by
    rw [div_lt_iff₀ hden]
    have hmul : C * ((b : ℝ) * (C - 1)) < ε * (a : ℝ) := by
      rw [div_lt_iff₀ hε] at ha_large
      linarith
    nlinarith [hε, hbCpos]
  linarith

/-- With one hard query the balanced work ratio has the exact closed form
`(a + 1) (k + 1) / (2 a + k + 1)`. -/
theorem balanced_ratio_hard_one (k a : ℕ) (hk : 2 ≤ k) :
    (balancedFixedWork k a 1 : ℝ) / (balancedOracleWork k a 1 : ℝ) =
      (((a : ℝ) + 1) * ((k : ℝ) + 1)) / (2 * (a : ℝ) + (k : ℝ) + 1) := by
  have h := balanced_ratio_eq k a 1 hk (by norm_num)
  rw [h]
  unfold balancedRatio
  have hden : 2 * (a : ℝ) + (↑(1 : ℕ) : ℝ) * ((k : ℝ) + 1) =
      2 * (a : ℝ) + (k : ℝ) + 1 := by ring
  rw [hden]
  norm_num

/-- `(k + 1) / 2` is exactly `(1 + sqrt N) / 2` when `N = k^2`. -/
theorem balanced_separation_one_add_sqrt (k N : ℕ) (hN : N = k ^ 2) :
    ((k : ℝ) + 1) / 2 = (1 + Real.sqrt (N : ℝ)) / 2 := by
  subst N
  congr 1
  rw [show ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 by push_cast; ring]
  have hsqrt : Real.sqrt ((k : ℝ) ^ 2) = (k : ℝ) :=
    Real.sqrt_sq (by exact_mod_cast Nat.zero_le k : (0 : ℝ) ≤ (k : ℝ))
  linarith

/-- **Balanced fixed versus oracle separation.**  On `k` lists of size `k`
(`N = k^2` points), fixed `nprobe = k` costs `k + k^2` per query, while a
per-query oracle spends `k + k` on the `a` easy queries and `k + k^2` on the
`b` hard ones.  The ratio is exactly the closed form, and tends to
`(k + 1) / 2 = (1 + sqrt N) / 2`. -/
theorem fixed_vs_oracle_balanced_gap (k a b : ℕ) (hk : 2 ≤ k) (hb : 1 ≤ b) :
    (balancedFixedWork k a b : ℝ) / (balancedOracleWork k a b : ℝ) =
        balancedRatio k a b ∧
      (∀ ε > 0, ∃ a₀ : ℕ, ∀ a, a₀ ≤ a →
        ((k : ℝ) + 1) / 2 - ε <
          (balancedFixedWork k a b : ℝ) / (balancedOracleWork k a b : ℝ)) ∧
      (balancedFixedWork k a 1 : ℝ) / (balancedOracleWork k a 1 : ℝ) =
        (((a : ℝ) + 1) * ((k : ℝ) + 1)) / (2 * (a : ℝ) + (k : ℝ) + 1) := by
  refine ⟨balanced_ratio_eq k a b hk hb, ?_, balanced_ratio_hard_one k a hk⟩
  intro ε hε
  obtain ⟨a₀, ha₀⟩ := balanced_separation_eps k b hk hb ε hε
  refine ⟨a₀, fun a ha => ?_⟩
  rw [balanced_ratio_eq k a b hk hb]
  exact ha₀ a ha

/-- The unique optimal spherical `k`-means instance behind the hard queries:
its rank-`k` list requires a full scan while its retuned rank-1 list needs one
probe. -/
theorem spherical_hard_query_work (k : ℕ) (hk : 2 ≤ k) :
    ∃ (x : Fin k × Fin k → SphericalGap.Vectors.Space k)
      (q : SphericalGap.Vectors.Space k) (z : Fin k),
      SphericalGap.CosineGap x q z ∧
        FlatScan.work (Fin k)
            (fun i => -⟪q, SphericalGap.meanDirection x i⟫_ℝ) k = k + k * k ∧
        FlatScan.work (Fin k)
            (fun i => -⟪q, SphericalGap.retunedDirection x z i⟫_ℝ) 1 = k + k := by
  obtain ⟨x, q, z, h⟩ := SphericalGap.cosine_gap k hk
  exact ⟨x, q, z, h, h.scans.mean_work, h.scans.retuned_work⟩

/-- Total work of fixed `nprobe = 2` on `a` easy queries and one hard query,
with list sizes `1` and `N - 1`. -/
def unbalancedFixedWork (N a : ℕ) : ℕ := (a + 1) * (2 + N)

/-- Oracle work for the unbalanced family: `a` probes of the singleton list
and one full scan. -/
def unbalancedOracleWork (N a : ℕ) : ℕ := 3 * a + (2 + N)

/-- Closed-form ratio for the unbalanced family. -/
def unbalancedRatio (N a : ℕ) : ℝ :=
  (((a : ℝ) + 1) * ((N : ℝ) + 2)) / (3 * (a : ℝ) + (N : ℝ) + 2)

/-- The unbalanced work ratio is the displayed closed form. -/
theorem unbalanced_ratio_eq (N a : ℕ) (hN : 2 ≤ N) :
    (unbalancedFixedWork N a : ℝ) / (unbalancedOracleWork N a : ℝ) =
      unbalancedRatio N a := by
  have hden1 : ((unbalancedOracleWork N a : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < unbalancedOracleWork N a := by
      unfold unbalancedOracleWork
      positivity
    exact_mod_cast hpos.ne'
  have hden2 : 3 * (a : ℝ) + (N : ℝ) + 2 ≠ 0 := by positivity
  rw [unbalancedRatio]
  field_simp [hden1, hden2]
  unfold unbalancedFixedWork unbalancedOracleWork
  push_cast
  ring

/-- The unbalanced ratio tends to `(N + 2) / 3`. -/
theorem unbalanced_separation_eps (N : ℕ) (hN : 2 ≤ N) :
    ∀ ε > 0, ∃ a₀ : ℕ, ∀ a, a₀ ≤ a →
      ((N : ℝ) + 2) / 3 - ε < unbalancedRatio N a := by
  intro ε hε
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : 0 ≤ (N : ℝ) - 1 := by linarith
  have hN2 : 0 ≤ (N : ℝ) + 2 := by linarith
  have hnum_nonneg : 0 ≤ ((N : ℝ) + 2) * ((N : ℝ) - 1) := mul_nonneg hN2 hN1
  have hcoef_nonneg : 0 ≤ ((N : ℝ) + 2) * ((N : ℝ) - 1) / (3 * ε) :=
    div_nonneg hnum_nonneg (by positivity)
  obtain ⟨a₀, ha₀⟩ := exists_nat_gt (((N : ℝ) + 2) * ((N : ℝ) - 1) / (3 * ε))
  refine ⟨a₀, fun a ha => ?_⟩
  have haR : (a₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_large : ((N : ℝ) + 2) * ((N : ℝ) - 1) / (3 * ε) < (a : ℝ) :=
    lt_of_lt_of_le ha₀ haR
  have hden : 0 < 3 * (a : ℝ) + (N : ℝ) + 2 := by positivity
  have hdiff : ((N : ℝ) + 2) / 3 - unbalancedRatio N a =
      ((N : ℝ) + 2) * ((N : ℝ) - 1) / (3 * (3 * (a : ℝ) + (N : ℝ) + 2)) := by
    rw [unbalancedRatio]
    field_simp
    ring
  have hsmall : ((N : ℝ) + 2) * ((N : ℝ) - 1) /
      (3 * (3 * (a : ℝ) + (N : ℝ) + 2)) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (3 * (a : ℝ) + (N : ℝ) + 2))]
    have hmul : ((N : ℝ) + 2) * ((N : ℝ) - 1) < 3 * ε * (a : ℝ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ε)] at ha_large
      nlinarith
    nlinarith [hε]
  linarith

/-- **Unbalanced fixed versus oracle separation.**  With `k = 2` lists of
sizes `1` and `N - 1`, fixed `nprobe = 2` costs `N + 2` per query, while the
oracle costs `3` on the `a` easy (singleton-list) queries and `N + 2` on the
one hard query.  The ratio tends to `(N + 2) / 3`, i.e. it is linear in `N`. -/
theorem fixed_vs_oracle_unbalanced_gap (N a : ℕ) (hN : 2 ≤ N) :
    (unbalancedFixedWork N a : ℝ) / (unbalancedOracleWork N a : ℝ) =
        unbalancedRatio N a ∧
      (∀ ε > 0, ∃ a₀ : ℕ, ∀ a, a₀ ≤ a →
        ((N : ℝ) + 2) / 3 - ε <
          (unbalancedFixedWork N a : ℝ) / (unbalancedOracleWork N a : ℝ)) := by
  refine ⟨unbalanced_ratio_eq N a hN, ?_⟩
  intro ε hε
  obtain ⟨a₀, ha₀⟩ := unbalanced_separation_eps N hN ε hε
  refine ⟨a₀, fun a ha => ?_⟩
  rw [unbalanced_ratio_eq N a hN]
  exact ha₀ a ha


/-! ## Theorem D: the price of certainty -/

/-- Coordinate basis vector `e_i`. -/
def e {k : ℕ} [NeZero k] (i : Fin k) : Vec k := EuclideanSpace.single i 1

/-- The reserved orthogonal direction `u = e_0`. -/
def u {k : ℕ} [NeZero k] : Vec k := e (0 : Fin k)

theorem inner_e_e {k : ℕ} [NeZero k] (i j : Fin k) (a b : ℝ) :
    ⟪a • e i, b • e j⟫_ℝ = if i = j then a * b else 0 := by
  by_cases hij : i = j
  · subst j
    simp [e, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left]
    ring
  · simp [e, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, hij]

theorem norm_axis_add_sq {k : ℕ} [NeZero k] (i j : Fin k) (hij : i ≠ j) (a b : ℝ) :
    ‖a • e i + b • e j‖^2 = a^2 + b^2 := by
  rw [norm_add_sq_real, inner_e_e]
  have hnorm (i : Fin k) (c : ℝ) : ‖c • e i‖ = ‖c‖ := by
    rw [norm_smul]
    simp [e]
  rw [hnorm i a, hnorm j b]
  simp [hij, Real.norm_eq_abs, sq_abs]

theorem norm_axis_sq {k : ℕ} [NeZero k] (i : Fin k) (a : ℝ) :
    ‖a • e i‖^2 = a^2 := by
  rw [norm_smul]
  simp [e, Real.norm_eq_abs, sq_abs]


/-- The centroids: list `0` has centre `0`, and list `j ≠ 0` has centre
`2 e_j`. -/
def centroid {k : ℕ} [NeZero k] (j : Fin k) : Vec k :=
  if j = 0 then 0 else (2 : ℝ) • e j

/-- Radius of the first list. -/
def rho0 (k : ℕ) [NeZero k] : ℝ :=
  ∑ s ∈ Finset.univ.erase (0 : Fin k),
    (11 / 10 + (s.val : ℝ) / ((100 * k : ℕ) : ℝ))

/-- Coefficients of the first list along `u`: one negative balancing point and
`k - 1` positive distinct points. -/
def list0Coeff (k : ℕ) [NeZero k] (t : Fin k) : ℝ :=
  if t = 0 then -rho0 k
  else 11 / 10 + (t.val : ℝ) / ((100 * k : ℕ) : ℝ)

/-- First list, all points on the line spanned by `u`. -/
def list0Point (k : ℕ) [NeZero k] (t : Fin k) : Vec k :=
  list0Coeff k t • u

/-- The points of list `j ≠ 0`: the mean-preserving realization with the
prescribed extreme point `3.01 e_j`. -/
def listJPoint {k : ℕ} [NeZero k] (j : Fin k) (t : Fin k) : Vec k :=
  meanPointList (m := k) (centroid j) ((301 / 100 : ℝ) • e j) t

/-- The actual database: list `0` is the balanced `u`-line, and list `j ≠ 0`
is the explicit near-centre construction. -/
def D {k : ℕ} [NeZero k] (i : Fin k) (t : Fin k) : Vec k :=
  if i = 0 then list0Point k t else listJPoint i t

/-- The radius certificate for the actual database. -/
def rhoD {k : ℕ} [NeZero k] (i : Fin k) : ℝ :=
  if i = 0 then rho0 k else 101 / 100

/-- The modified point for the adversarial list `j ≠ 0`: at `1.01 e_j`, just
inside the ball and strictly closer to the query `0` than every point of the
original list `0`. -/
def advPoint {k : ℕ} [NeZero k] (j : Fin k) (t : Fin k) : Vec k :=
  meanPointList (m := k) (centroid j) ((101 / 100 : ℝ) • e j) t

/-- Replace only list `j` by the adversarial realization. -/
def Dav {k : ℕ} [NeZero k] (j : Fin k) (i : Fin k) (t : Fin k) : Vec k :=
  if i = j then advPoint j t else D i t


theorem rho0_nonneg (k : ℕ) [NeZero k] : 0 ≤ rho0 k := by
  unfold rho0
  apply Finset.sum_nonneg
  intro s hs
  have hden : (0 : ℝ) ≤ ((100 * k : ℕ) : ℝ) := by positivity
  exact add_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) hden)

theorem rho0_term_nonneg (k : ℕ) [NeZero k] (s : Fin k) :
    0 ≤ 11 / 10 + (s.val : ℝ) / ((100 * k : ℕ) : ℝ) := by
  have hden : (0 : ℝ) ≤ ((100 * k : ℕ) : ℝ) := by positivity
  exact add_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) hden)

theorem rho0_term_pos (k : ℕ) [NeZero k] (s : Fin k) :
    0 < 11 / 10 + (s.val : ℝ) / ((100 * k : ℕ) : ℝ) := by
  have hden : (0 : ℝ) < ((100 * k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne k))
  have hnonneg : 0 ≤ (s.val : ℝ) / ((100 * k : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hden.le
  linarith

theorem rho0_pos {k : ℕ} [NeZero k] (hk : 2 ≤ k) : 0 < rho0 k := by
  let s : Fin k := ⟨1, by omega⟩
  have hmem : s ∈ Finset.univ.erase (0 : Fin k) := by
    simp [s]
  have hle : 11 / 10 + (s.val : ℝ) / ((100 * k : ℕ) : ℝ) ≤ rho0 k := by
    unfold rho0
    exact Finset.single_le_sum (fun t _ => rho0_term_nonneg k t) hmem
  have hterm : 0 < 11 / 10 + (s.val : ℝ) / ((100 * k : ℕ) : ℝ) :=
    rho0_term_pos k s
  linarith

theorem list0Coeff_zero (k : ℕ) [NeZero k] : list0Coeff k (0 : Fin k) = -rho0 k := by
  simp [list0Coeff]

theorem list0Coeff_of_ne {k : ℕ} [NeZero k] {t : Fin k} (ht : t ≠ 0) :
    list0Coeff k t = 11 / 10 + (t.val : ℝ) / ((100 * k : ℕ) : ℝ) := by
  simp [list0Coeff, ht]

theorem list0Coeff_pos {k : ℕ} [NeZero k] {t : Fin k} (ht : t ≠ 0) :
    0 < list0Coeff k t := by
  rw [list0Coeff_of_ne ht]
  exact rho0_term_pos k t

theorem sum_list0Coeff (k : ℕ) [NeZero k] :
    (∑ t : Fin k, list0Coeff k t) = 0 := by
  rw [← Finset.add_sum_erase (Finset.univ) (list0Coeff k) (Finset.mem_univ (0 : Fin k))]
  have herase : (∑ t ∈ Finset.univ.erase (0 : Fin k), list0Coeff k t) = rho0 k := by
    unfold rho0
    apply Finset.sum_congr rfl
    intro t ht
    rw [list0Coeff_of_ne (Finset.mem_erase.mp ht).1]
  rw [list0Coeff_zero, herase, neg_add_cancel]

theorem list0Coeff_le_rho0 {k : ℕ} [NeZero k] (t : Fin k) :
    list0Coeff k t ≤ rho0 k := by
  by_cases ht : t = 0
  · rw [ht, list0Coeff_zero]
    linarith [rho0_nonneg k]
  · rw [list0Coeff_of_ne ht]
    unfold rho0
    exact Finset.single_le_sum (fun s _ => rho0_term_nonneg k s)
      (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩)

theorem abs_list0Coeff_le_rho0 {k : ℕ} [NeZero k] (t : Fin k) :
    |list0Coeff k t| ≤ rho0 k := by
  by_cases ht : t = 0
  · rw [ht, list0Coeff_zero, abs_neg, abs_of_nonneg (rho0_nonneg k)]
  · rw [abs_of_nonneg (list0Coeff_pos ht).le]
    exact list0Coeff_le_rho0 t

theorem list0_norm_le_rho0 {k : ℕ} [NeZero k] (t : Fin k) :
    ‖list0Point k t‖ ≤ rho0 k := by
  rw [list0Point, norm_smul]
  have hu : ‖u (k := k)‖ = 1 := by simp [u, e]
  rw [hu, mul_one, Real.norm_eq_abs]
  exact abs_list0Coeff_le_rho0 t

theorem list0_norm_gt {k : ℕ} [NeZero k] (hk : 3 ≤ k) (t : Fin k) :
    101 / 100 < ‖list0Point k t‖ := by
  rw [list0Point, norm_smul]
  have hu : ‖u (k := k)‖ = 1 := by simp [u, e]
  rw [hu, mul_one, Real.norm_eq_abs]
  by_cases ht : t = 0
  · rw [ht, list0Coeff_zero, abs_neg, abs_of_nonneg (rho0_nonneg k)]
    let s : Fin k := ⟨1, by omega⟩
    have hmem : s ∈ Finset.univ.erase (0 : Fin k) := by
      simp [s]
    have hle : 11 / 10 + (s.val : ℝ) / ((100 * k : ℕ) : ℝ) ≤ rho0 k := by
      unfold rho0
      exact Finset.single_le_sum (fun t _ => rho0_term_nonneg k t) hmem
    have hterm : 101 / 100 < 11 / 10 + (s.val : ℝ) / ((100 * k : ℕ) : ℝ) := by
      have hden : (0 : ℝ) < ((100 * k : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne k))
      have hnonneg : 0 ≤ (s.val : ℝ) / ((100 * k : ℕ) : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) hden.le
      linarith
    linarith
  · rw [abs_of_nonneg (list0Coeff_pos ht).le]
    rw [list0Coeff_of_ne ht]
    have hden : (0 : ℝ) < ((100 * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne k))
    have hnonneg : 0 ≤ (t.val : ℝ) / ((100 * k : ℕ) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hden.le
    linarith

theorem list0Point_injective {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    Function.Injective (list0Point k) := by
  intro t s h
  have hcoeff : list0Coeff k t = list0Coeff k s := by
    have := congrArg (fun v : Vec k => v (0 : Fin k)) h
    simpa [list0Point, u, e, EuclideanSpace.single_apply] using this
  have hrho : 0 < rho0 k := rho0_pos hk
  have hden : (0 : ℝ) < ((100 * k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne k))
  by_cases ht : t = 0
  · subst t
    by_cases hs : s = 0
    · exact hs.symm
    · rw [list0Coeff_zero, list0Coeff_of_ne hs] at hcoeff
      have hpos := list0Coeff_pos hs
      rw [list0Coeff_of_ne hs] at hpos
      linarith
  · by_cases hs : s = 0
    · subst s
      rw [list0Coeff_zero, list0Coeff_of_ne ht] at hcoeff
      have hpos := list0Coeff_pos ht
      rw [list0Coeff_of_ne ht] at hpos
      linarith
    · rw [list0Coeff_of_ne ht, list0Coeff_of_ne hs] at hcoeff
      have hval : (t.val : ℝ) = (s.val : ℝ) := by
        field_simp [hden.ne'] at hcoeff
        linarith
      exact Fin.ext (by exact_mod_cast hval)


theorem centroid_zero (k : ℕ) [NeZero k] : centroid (0 : Fin k) = 0 := by
  simp [centroid]

theorem centroid_of_ne {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) :
    centroid j = (2 : ℝ) • e j := by
  simp [centroid, hj]

theorem D_zero {k : ℕ} [NeZero k] (t : Fin k) :
    D (0 : Fin k) t = list0Point k t := by
  simp [D]

theorem D_of_ne {k : ℕ} [NeZero k] {i : Fin k} (hi : i ≠ 0) (t : Fin k) :
    D i t = listJPoint i t := by
  simp [D, hi]

theorem Dav_self {k : ℕ} [NeZero k] (j : Fin k) (t : Fin k) :
    Dav j j t = advPoint j t := by
  simp [Dav]

theorem Dav_of_ne {k : ℕ} [NeZero k] {j i : Fin k} (hij : i ≠ j) (t : Fin k) :
    Dav j i t = D i t := by
  simp [Dav, hij]

theorem listJPoint_zero {k : ℕ} [NeZero k] (j : Fin k) :
    listJPoint j (0 : Fin k) = ((301 / 100 : ℝ) • e j) := by
  simp [listJPoint]

theorem listJPoint_of_ne {k : ℕ} [NeZero k] (j : Fin k) {t : Fin k} (ht : t ≠ 0) :
    listJPoint j t =
      centroid j - (((k : ℝ) - 1)⁻¹) • (((301 / 100 : ℝ) • e j) - centroid j) := by
  rw [listJPoint, meanPointList_of_ne _ _ ht]

theorem listJPoint_axis {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0)
    {t : Fin k} (ht : t ≠ 0) :
    listJPoint j t = (2 - ((k : ℝ) - 1)⁻¹ * (101 / 100)) • e j := by
  have hx : ((301 / 100 : ℝ) • e j - centroid j) = (101 / 100 : ℝ) • e j := by
    rw [centroid_of_ne hj]
    module
  rw [listJPoint_of_ne j ht, hx, centroid_of_ne hj, smul_smul, ← sub_smul]

theorem listJ_scalar_bounds {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (0 : ℝ) < 2 - ((k : ℝ) - 1)⁻¹ * (101 / 100) ∧
      101 / 100 < 2 - ((k : ℝ) - 1)⁻¹ * (101 / 100) := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hinv_le : ((k : ℝ) - 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℝ) < 2) hk1
  have hinv_le' : ((k : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
    simpa using hinv_le
  have hmul : ((k : ℝ) - 1)⁻¹ * (101 / 100) ≤ (1 / 2) * (101 / 100) :=
    mul_le_mul_of_nonneg_right hinv_le' (by norm_num)
  constructor <;> nlinarith

theorem listJ_norm_gt {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) : 101 / 100 < ‖listJPoint j t‖ := by
  by_cases ht : t = 0
  · rw [ht, listJPoint_zero, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  · rw [listJPoint_axis hj ht, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    have hb := listJ_scalar_bounds (k := k) hk
    rw [abs_of_pos hb.1]
    exact hb.2


theorem advPoint_zero {k : ℕ} [NeZero k] (j : Fin k) :
    advPoint j (0 : Fin k) = ((101 / 100 : ℝ) • e j) := by
  simp [advPoint]

theorem advPoint_norm {k : ℕ} [NeZero k] (j : Fin k) :
    ‖advPoint j (0 : Fin k)‖ = 101 / 100 := by
  rw [advPoint_zero, norm_smul]
  have he : ‖e (k := k) j‖ = 1 := by simp [e]
  rw [he, mul_one, Real.norm_eq_abs]
  norm_num

theorem agreeOnOpened_Dav {k : ℕ} [NeZero k] (j : Fin k)
    (S : Finset (Fin k)) (hjS : j ∉ S) :
    AgreeOnOpened D (Dav j) S := by
  intro i hiS t
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  rw [Dav_of_ne hij t]

/-- In the adversarial database `Dav j`, no opened list contains a global
nearest neighbor whenever `j` itself is unopened. -/
theorem Dav_not_prefixExact {k : ℕ} [NeZero k] (hk : 3 ≤ k) (j : Fin k)
    (S : Finset (Fin k)) (hjS : j ∉ S) :
    ¬ PrefixExact (q := (0 : Vec k)) (Dav j) S := by
  rintro ⟨i, hiS, t, hmin⟩
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  have h_i_gt : 101 / 100 < ‖(0 : Vec k) - Dav j i t‖ := by
    rw [Dav_of_ne hij t, zero_sub, norm_neg]
    by_cases hi0 : i = 0
    · subst i
      rw [D_zero]
      exact list0_norm_gt hk t
    · rw [D_of_ne hi0]
      exact listJ_norm_gt hk hi0 t
  have h_adv : ‖(0 : Vec k) - Dav j j (0 : Fin k)‖ = 101 / 100 := by
    rw [Dav_self, zero_sub, norm_neg, advPoint_norm]
  have hle := hmin j (0 : Fin k)
  rw [h_adv] at hle
  linarith

theorem norm_list0Point_eq {k : ℕ} [NeZero k] (t : Fin k) :
    ‖list0Point k t‖ = |list0Coeff k t| := by
  rw [list0Point, norm_smul]
  have hu : ‖u (k := k)‖ = 1 := by simp [u, e]
  rw [hu, mul_one, Real.norm_eq_abs]

theorem listJ_scalar_gt_six_fifths {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (6 / 5 : ℝ) < 2 - ((k : ℝ) - 1)⁻¹ * (101 / 100) := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hinv_le : ((k : ℝ) - 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℝ) < 2) hk1
  have hinv_le' : ((k : ℝ) - 1)⁻¹ ≤ 1 / 2 := by simpa using hinv_le
  have hmul : ((k : ℝ) - 1)⁻¹ * (101 / 100) ≤ (1 / 2) * (101 / 100) :=
    mul_le_mul_of_nonneg_right hinv_le' (by norm_num)
  nlinarith

theorem listJ_norm_gt_six_fifths {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k}
    (hj : j ≠ 0) (t : Fin k) : (6 / 5 : ℝ) < ‖listJPoint j t‖ := by
  by_cases ht : t = 0
  · rw [ht, listJPoint_zero, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  · rw [listJPoint_axis hj ht, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    have hb := listJ_scalar_bounds (k := k) hk
    rw [abs_of_pos hb.1]
    exact listJ_scalar_gt_six_fifths hk

theorem list0_z1_norm_lt_six_fifths {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ‖list0Point k (⟨1, by omega⟩ : Fin k)‖ < 6 / 5 := by
  let z : Fin k := ⟨1, by omega⟩
  have hz : z ≠ 0 := by
    intro h
    have : (z : ℕ) = 0 := congrArg Fin.val h
    simp [z] at this
  rw [norm_list0Point_eq, list0Coeff_of_ne hz]
  rw [abs_of_pos (rho0_term_pos k z)]
  have hdenpos : (0 : ℝ) < ((100 * k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne k))
  have hden : (300 : ℝ) ≤ ((100 * k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left 100 hk
  have hinv : ((100 * k : ℕ) : ℝ)⁻¹ ≤ (300 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num : (0 : ℝ) < 300) hden
  have hzval : (z.val : ℝ) = 1 := by norm_num [z]
  rw [hzval, one_div]
  have h300 : (300 : ℝ)⁻¹ = 1 / 300 := by norm_num
  linarith

theorem list0_norm_z1_le {k : ℕ} [NeZero k] (hk : 3 ≤ k) (t : Fin k) :
    ‖list0Point k (⟨1, by omega⟩ : Fin k)‖ ≤ ‖list0Point k t‖ := by
  let z : Fin k := ⟨1, by omega⟩
  have hz : z ≠ 0 := by
    intro h
    have : (z : ℕ) = 0 := congrArg Fin.val h
    simp [z] at this
  rw [norm_list0Point_eq, norm_list0Point_eq]
  by_cases ht : t = 0
  · rw [ht, list0Coeff_zero, abs_neg, abs_of_nonneg (rho0_nonneg k),
      abs_of_pos (list0Coeff_pos hz)]
    exact list0Coeff_le_rho0 z
  · rw [abs_of_pos (list0Coeff_pos hz), abs_of_pos (list0Coeff_pos ht),
      list0Coeff_of_ne hz, list0Coeff_of_ne ht]
    have hdenpos : (0 : ℝ) < ((100 * k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne k))
    have htval : (1 : ℝ) ≤ (t.val : ℝ) := by
      have htpos : 0 < t.val := Nat.pos_of_ne_zero (by
        intro h
        exact ht (Fin.ext h))
      exact_mod_cast htpos
    have hzval : (z.val : ℝ) = 1 := by norm_num [z]
    rw [hzval]
    have hdiv : (1 : ℝ) / ((100 * k : ℕ) : ℝ) ≤
        (t.val : ℝ) / ((100 * k : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right htval hdenpos.le
    linarith

theorem D_oracle_exact {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    PrefixExact (q := (0 : Vec k)) D ({0} : Finset (Fin k)) := by
  let z : Fin k := ⟨1, by omega⟩
  refine ⟨0, by simp, z, ?_⟩
  intro j t
  simp only [zero_sub, norm_neg]
  by_cases hj : j = 0
  · subst j
    rw [D_zero]
    exact list0_norm_z1_le hk t
  · rw [D_of_ne hj]
    have hlow := listJ_norm_gt_six_fifths hk hj t
    have hup : ‖list0Point k z‖ < 6 / 5 := by
      simpa [z] using list0_z1_norm_lt_six_fifths hk
    rw [D_zero]
    linarith

/-- Work of opening the lists in `S` on a database of `k` lists of size `k`:
`k` centroid scores plus one scan cost per opened list. -/
def openedWork (k : ℕ) (S : Finset (Fin k)) : ℕ := k + S.card * k

theorem openedWork_univ {k : ℕ} [NeZero k] :
    openedWork k (Finset.univ : Finset (Fin k)) = k + k * k := by
  simp [openedWork]

theorem openedWork_singleton {k : ℕ} [NeZero k] :
    openedWork k ({0} : Finset (Fin k)) = k + k := by
  simp [openedWork]

/-- **Price of certainty, work ratio.**  An exact rule must open all `k` lists
on `D`, costing `k + k^2`, while the per-query oracle opens only list `0`,
costing `k + k`.  The exact ratio is `(k + 1) / 2 = (1 + sqrt (k^2)) / 2`. -/
theorem price_of_certainty_work_ratio {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (openedWork k (Finset.univ : Finset (Fin k)) : ℝ) /
        (openedWork k ({0} : Finset (Fin k)) : ℝ) =
      ((k : ℝ) + 1) / 2 := by
  rw [openedWork_univ, openedWork_singleton]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  push_cast
  field_simp
  ring


/-- If the lower bound `‖q - c‖ - ρ` is below a positive threshold `t`, then
the ball of radius `ρ` contains a point whose distance to `q` is below `t`. -/
theorem exists_ball_point_lt {d : ℕ} (q c : Vec d) (ρ t : ℝ)
    (hρ : 0 ≤ ρ) (ht : 0 < t) (hbad : ‖q - c‖ - ρ < t) :
    ∃ x : Vec d, ‖x - c‖ ≤ ρ ∧ ‖q - x‖ < t := by
  by_cases hd : ‖q - c‖ ≤ ρ
  · exact ⟨q, hd, by simpa using ht⟩
  · have hd' : ρ < ‖q - c‖ := lt_of_not_ge hd
    have hrpos : 0 < ‖q - c‖ := lt_of_le_of_lt hρ hd'
    let r : ℝ := ‖q - c‖
    let u : Vec d := r⁻¹ • (q - c)
    have hu : ‖u‖ = 1 := by
      rw [show u = r⁻¹ • (q - c) by rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hrpos)]
      exact inv_mul_cancel₀ hrpos.ne'
    have hr : r - ρ < t := hbad
    refine ⟨c + ρ • u, ?_, ?_⟩
    · have hsub : c + ρ • u - c = ρ • u := by abel
      rw [hsub, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hρ]
    · have hqsub : q - (c + ρ • u) = (r - ρ) • u := by
        have hinv : ‖q - c‖ * ‖q - c‖⁻¹ = 1 := mul_inv_cancel₀ hrpos.ne'
        rw [show u = r⁻¹ • (q - c) by rfl, show r = ‖q - c‖ by rfl]
        simp only [smul_sub, smul_smul]
        have hscalar : (‖q - c‖ - ρ) * ‖q - c‖⁻¹ = 1 - ρ * ‖q - c‖⁻¹ := by
          rw [sub_mul, hinv]
        rw [hscalar]
        module
      rw [hqsub, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < r - ρ)]
      exact hr

/-- Lower-bound form of `safe_prefix_stop_instance_optimal`: if an unopened
list's L2 lower bound is strictly below the best opened distance (which is
positive), then an exact prefix rule cannot stop. -/
theorem safe_prefix_stop_instance_optimal_of_lower_bound {d k m : ℕ} [NeZero m]
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (R : MetadataRule (d := d) (k := k) (m := m) q c ρ)
    (D : Fin k → Fin m → Vec d)
    (S : Finset (Fin k)) (j : Fin k) (y : Vec d)
    (hstop : R.stop D S) (hj : j ∉ S)
    (hball : BallRadiusOK D c ρ) (hmean : MeansOK D c)
    (hρ : 0 ≤ ρ j) (hm : 2 ≤ m)
    (_hy : ∃ i ∈ S, ∃ t, D i t = y)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hbestpos : 0 < ‖q - y‖)
    (hbad : l2LowerBound q c ρ j < ‖q - y‖) :
    False := by
  obtain ⟨x, hxball, hxlt⟩ :=
    exists_ball_point_lt q (c j) (ρ j) ‖q - y‖ hρ hbestpos (by
      simpa [l2LowerBound] using hbad)
  exact safe_prefix_stop_instance_optimal q c ρ R D S j y x hstop hj hball hmean hρ
    hm _hy hbest hxball hxlt


theorem sum_list0Point (k : ℕ) [NeZero k] :
    (∑ t : Fin k, list0Point k t) = 0 := by
  simp only [list0Point]
  rw [← Finset.sum_smul, sum_list0Coeff, zero_smul]

theorem sum_listJPoint {k : ℕ} [NeZero k] (hk : 3 ≤ k) (j : Fin k) :
    (∑ t : Fin k, listJPoint j t) = (k : ℝ) • centroid j := by
  simpa [listJPoint] using
    meanPointList_sum (m := k) (centroid j) ((301 / 100 : ℝ) • e j) (by omega)

theorem listJ_ball {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) : ‖listJPoint j t - centroid j‖ ≤ 101 / 100 := by
  have hx : ((301 / 100 : ℝ) • e j - centroid j) = (101 / 100 : ℝ) • e j := by
    rw [centroid_of_ne hj]
    module
  have hxnorm : ‖((301 / 100 : ℝ) • e j - centroid j)‖ = 101 / 100 := by
    rw [hx, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  have h := meanPointList_radius (m := k) (centroid j)
    ((301 / 100 : ℝ) • e j) (101 / 100) (by norm_num) hxnorm.le (by omega) t
  simpa [listJPoint] using h

theorem D_ball {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    BallRadiusOK (D (k := k)) (centroid (k := k)) (rhoD (k := k)) := by
  intro i t
  by_cases hi : i = 0
  · subst i
    rw [D_zero, rhoD, centroid_zero]
    simpa using list0_norm_le_rho0 t
  · rw [D_of_ne hi, rhoD]
    simp only [if_neg hi]
    exact listJ_ball hk hi t

theorem D_mean {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ∀ i, (∑ t : Fin k, D i t) = (k : ℝ) • centroid i := by
  intro i
  by_cases hi : i = 0
  · subst i
    rw [centroid_zero, smul_zero]
    simpa [D_zero] using sum_list0Point k
  · rw [show (∑ t, D i t) = ∑ t, listJPoint i t by
      apply Finset.sum_congr rfl
      intro t _
      rw [D_of_ne hi]]
    exact sum_listJPoint hk i


/-- A point `a e_j` on the positive `j`-axis belongs to the Voronoi cell of
`c_j = 2 e_j` for every `1 ≤ a`. -/
theorem axis_voronoi_centroid {k : ℕ} [NeZero k] {j i : Fin k} (hj : j ≠ 0)
    (hij : i ≠ j) {a : ℝ} (ha : 1 ≤ a) :
    ‖a • e j - centroid j‖ ≤ ‖a • e j - centroid i‖ := by
  by_cases hi0 : i = 0
  · subst i
    rw [centroid_zero, centroid_of_ne hj]
    rw [show a • e j - 0 = a • e j by rw [sub_zero],
      show a • e j - (2 : ℝ) • e j = (a - 2) • e j by rw [sub_smul]]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_axis_sq, norm_axis_sq]
    nlinarith
  · rw [centroid_of_ne hi0, centroid_of_ne hj]
    rw [show a • e j - (2 : ℝ) • e i = a • e j + ((-2 : ℝ) • e i) by module,
      show a • e j - (2 : ℝ) • e j = (a - 2) • e j by rw [sub_smul]]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_axis_add_sq j i (Ne.symm hij), norm_axis_sq]
    nlinarith

/-- Two distinct centroids are at least `2` apart. -/
theorem centroid_sep {k : ℕ} [NeZero k] {i j : Fin k} (hij : i ≠ j) :
    (2 : ℝ) ≤ ‖centroid i - centroid j‖ := by
  have hsq : (4 : ℝ) ≤ ‖centroid i - centroid j‖ ^ 2 := by
    by_cases hi0 : i = 0
    · subst i
      rw [centroid_zero]
      have hj0 : j ≠ 0 := fun h => hij h.symm
      rw [centroid_of_ne hj0]
      rw [show (0 : Vec k) - (2 : ℝ) • e j = ((-2 : ℝ) • e j) by module, norm_axis_sq]
      norm_num
    · by_cases hj0 : j = 0
      · subst j
        rw [centroid_zero, centroid_of_ne hi0]
        rw [show (2 : ℝ) • e i - 0 = (2 : ℝ) • e i by rw [sub_zero], norm_axis_sq]
        norm_num
      · rw [centroid_of_ne hi0, centroid_of_ne hj0]
        rw [show (2 : ℝ) • e i - (2 : ℝ) • e j = (2 : ℝ) • e i + ((-2 : ℝ) • e j) by module]
        rw [norm_axis_add_sq i j hij]
        norm_num
  apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)).mp
  norm_num
  exact hsq

/-- Every point of the first list lies in the Voronoi cell of the origin. -/
theorem list0_voronoi {k : ℕ} [NeZero k] (_hk : 3 ≤ k) (t : Fin k) :
    ∀ i, ‖list0Point k t - centroid 0‖ ≤ ‖list0Point k t - centroid i‖ := by
  intro i
  by_cases hi0 : i = 0
  · subst i
    rfl
  · rw [centroid_zero, centroid_of_ne hi0]
    rw [show list0Point k t - 0 = list0Point k t by rw [sub_zero]]
    rw [show list0Point k t = list0Coeff k t • u by rfl]
    rw [show u (k := k) = e (0 : Fin k) by rfl]
    rw [show list0Coeff k t • e (0 : Fin k) - (2 : ℝ) • e i =
      list0Coeff k t • e (0 : Fin k) + ((-2 : ℝ) • e i) by module]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_axis_add_sq (0 : Fin k) i (Ne.symm hi0), norm_axis_sq]
    nlinarith [sq_nonneg (list0Coeff k t)]

/-- Every point of a list `j ≠ 0` lies in the Voronoi cell of its own centre. -/
theorem listJ_voronoi {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) :
    ∀ i, ‖listJPoint j t - centroid j‖ ≤ ‖listJPoint j t - centroid i‖ := by
  intro i
  have hsep : ∀ i ≠ j, 2 * (1 : ℝ) ≤ ‖centroid i - centroid j‖ := by
    intro i hi
    simpa using centroid_sep hi
  have hm : 2 ≤ k := by omega
  have hρr : (101 / 100 : ℝ) ≤ ((k : ℝ) - 1) * 1 := by
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hxball : ‖((301 / 100 : ℝ) • e j) - centroid j‖ ≤ 101 / 100 := by
    have hx : ((301 / 100 : ℝ) • e j - centroid j) = (101 / 100 : ℝ) • e j := by
      rw [centroid_of_ne hj]
      module
    rw [hx, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  have hxV : ∀ i, ‖((301 / 100 : ℝ) • e j) - centroid j‖ ≤
      ‖((301 / 100 : ℝ) • e j) - centroid i‖ := by
    intro i
    by_cases hij : i = j
    · subst i
      rfl
    · exact axis_voronoi_centroid hj hij (by norm_num : (1 : ℝ) ≤ 301 / 100)
  have h := meanPointList_mem_voronoi (c := centroid) j 1 (101 / 100) hsep hm hρr
    ((301 / 100 : ℝ) • e j) hxball hxV t i
  simpa [listJPoint] using h

/-- The actual database is Voronoi consistent. -/
theorem D_voronoi {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    VoronoiListsConsistent (D (k := k)) (centroid (k := k)) := by
  intro i t i'
  by_cases hi : i = 0
  · subst i
    rw [D_zero, centroid_zero]
    exact list0_voronoi hk t i'
  · rw [D_of_ne hi]
    exact listJ_voronoi hk hi t i'


/-- The actual instance satisfies all public metadata: ball radii, exact
means, and Voronoi consistency. -/
theorem D_metadata {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    VoronoiMetadataConsistent (D (k := k)) (centroid (k := k)) (rhoD (k := k)) :=
  ⟨D_ball hk, D_mean hk, D_voronoi hk⟩

/-- The adversarial point `advPoint j ·` stays in the ball of radius
`rhoD j = 101/100`. -/
theorem advPoint_ball {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) : ‖advPoint j t - centroid j‖ ≤ 101 / 100 := by
  have hx : ‖((101 / 100 : ℝ) • e j) - centroid j‖ = 99 / 100 := by
    rw [centroid_of_ne hj]
    rw [show (101 / 100 : ℝ) • e j - (2 : ℝ) • e j = (-(99 / 100) : ℝ) • e j by
      rw [← sub_smul]
      norm_num, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  have hxle : ‖((101 / 100 : ℝ) • e j) - centroid j‖ ≤ 101 / 100 := by
    rw [hx]
    norm_num
  have h := meanPointList_radius (m := k) (centroid j) ((101 / 100 : ℝ) • e j)
    (101 / 100) (by norm_num) hxle (by omega) t
  simpa [advPoint] using h

/-- The adversarial point `advPoint j ·` stays in the Voronoi cell of `j`. -/
theorem advPoint_voronoi {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) :
    ∀ i, ‖advPoint j t - centroid j‖ ≤ ‖advPoint j t - centroid i‖ := by
  intro i
  have hsep : ∀ i ≠ j, 2 * (1 : ℝ) ≤ ‖centroid i - centroid j‖ := by
    intro i hi
    simpa using centroid_sep hi
  have hxball : ‖((101 / 100 : ℝ) • e j) - centroid j‖ ≤ 101 / 100 := by
    have hx : ((101 / 100 : ℝ) • e j) - centroid j = (-(99 / 100) : ℝ) • e j := by
      rw [centroid_of_ne hj, ← sub_smul]
      norm_num
    rw [hx, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  have hxV : ∀ i, ‖((101 / 100 : ℝ) • e j) - centroid j‖ ≤
      ‖((101 / 100 : ℝ) • e j) - centroid i‖ := by
    intro i
    by_cases hij : i = j
    · subst i
      rfl
    · exact axis_voronoi_centroid hj hij (by norm_num : (1 : ℝ) ≤ 101 / 100)
  have hρr : (101 / 100 : ℝ) ≤ ((k : ℝ) - 1) * 1 := by
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h := meanPointList_mem_voronoi (c := centroid) j 1 (101 / 100) hsep
    (by omega : 2 ≤ k) hρr ((101 / 100 : ℝ) • e j) hxball hxV t i
  simpa [advPoint] using h

/-- Replacing one nonzero list by `advPoint` preserves all Voronoi metadata. -/
theorem Dav_metadata {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    VoronoiMetadataConsistent (Dav j) (centroid (k := k)) (rhoD (k := k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i t
    by_cases hij : i = j
    · rw [hij, Dav_self, rhoD]
      simp only [if_neg hj]
      exact advPoint_ball hk hj t
    · rw [Dav_of_ne hij t]
      exact D_ball hk i t
  · intro i
    by_cases hij : i = j
    · rw [hij]
      rw [show (∑ t, Dav j j t) = ∑ t, advPoint j t by
        apply Finset.sum_congr rfl
        intro t _
        rw [Dav_self]]
      simpa [advPoint] using
        meanPointList_sum (m := k) (centroid j) ((101 / 100 : ℝ) • e j) (by omega)
    · rw [show (∑ t, Dav j i t) = ∑ t, D i t by
        apply Finset.sum_congr rfl
        intro t _
        rw [Dav_of_ne hij t]]
      exact D_mean hk i
  · intro i t i'
    by_cases hij : i = j
    · rw [hij, Dav_self]
      exact advPoint_voronoi hk hj t i'
    · rw [Dav_of_ne hij t]
      exact D_voronoi hk i t i'

/-- If list `0` is unopened, `D` itself is not prefix exact. -/
theorem not_prefixExact_D_of_zero_not_mem {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (S : Finset (Fin k)) (h0 : (0 : Fin k) ∉ S) :
    ¬ PrefixExact (q := (0 : Vec k)) (D (k := k)) S := by
  rintro ⟨i, hiS, t, hmin⟩
  have hi0 : i ≠ 0 := fun h => h0 (h ▸ hiS)
  have hlow : (6 / 5 : ℝ) < ‖(0 : Vec k) - D i t‖ := by
    rw [zero_sub, norm_neg, D_of_ne hi0]
    exact listJ_norm_gt_six_fifths hk hi0 t
  have hup : ‖(0 : Vec k) - D 0 (⟨1, by omega⟩ : Fin k)‖ < 6 / 5 := by
    rw [zero_sub, norm_neg, D_zero]
    exact list0_z1_norm_lt_six_fifths hk
  have hle := hmin 0 (⟨1, by omega⟩ : Fin k)
  linarith

/-- **Price of certainty, must-open form.**  On the actual instance `D` there
is a strict order: list `0` contains the answer, while every point of every
other list is farther from `q = 0` than `1.01`.  In the adversarial database
`Dav j` only list `j` changes, and its first point is at distance `1.01`.
Thus an exact Voronoi-metadata rule that stops with opened set `S` on `D`
cannot leave any list unopened: it must have `S = univ`. -/
theorem price_of_certainty_exact_must_open_all {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (R : VoronoiMetadataRule (d := k) (k := k) (m := k)
      (0 : Vec k) (centroid (k := k)) (rhoD (k := k)))
    (S : Finset (Fin k)) (hstop : R.stop D S) :
    S = Finset.univ := by
  by_contra hS
  have hproper : ∃ j : Fin k, j ∉ S := by
    by_contra h
    push_neg at h
    exact hS (Finset.eq_univ_of_forall h)
  obtain ⟨j, hjS⟩ := hproper
  by_cases hj0 : j = 0
  · have h0 : (0 : Fin k) ∉ S := by simpa [hj0] using hjS
    exact not_prefixExact_D_of_zero_not_mem hk S h0
      (R.exactness D S (D_metadata hk) hstop)
  · have hstop' : R.stop (Dav j) S :=
      R.agree D (Dav j) S (D_metadata hk) (Dav_metadata hk hj0) hstop
        (agreeOnOpened_Dav j S hjS)
    exact Dav_not_prefixExact hk j S hjS
      (R.exactness (Dav j) S (Dav_metadata hk hj0) hstop')

/-- **The price of certainty.**  The oracle opens only list `0` and is exact;
every exact rule with full ball/mean/Voronoi metadata, even with adaptive order,
must open all `k` lists on the same instance; the work ratio is `(k + 1) / 2`. -/
theorem price_of_certainty {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    PrefixExact (q := (0 : Vec k)) (D (k := k)) ({0} : Finset (Fin k)) ∧
      (∀ (R : VoronoiMetadataRule (d := k) (k := k) (m := k)
          (0 : Vec k) (centroid (k := k)) (rhoD (k := k)))
        (S : Finset (Fin k)), R.stop (D (k := k)) S → S = Finset.univ) ∧
      (openedWork k (Finset.univ : Finset (Fin k)) : ℝ) /
          (openedWork k ({0} : Finset (Fin k)) : ℝ) = ((k : ℝ) + 1) / 2 :=
  ⟨D_oracle_exact hk, fun R S hstop => price_of_certainty_exact_must_open_all hk R S hstop,
    price_of_certainty_work_ratio hk⟩


/-! ### A fully distinct realization for Theorem D -/

def deltaD (k : ℕ) [NeZero k] (t : Fin k) : ℝ :=
  if t = 0 then 0 else ((t.val : ℝ) - (k : ℝ) / 2) / (100 * (k : ℝ))

theorem sum_range_val_real (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have h := Finset.sum_range_id_mul_two k
  have hR : (((∑ i ∈ Finset.range k, i) * 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast [Nat.cast_sub hk] at hR
  linarith

theorem sum_deltaD (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    (∑ t : Fin k, deltaD k t) = 0 := by
  let f : Fin k → ℝ := fun t => ((t.val : ℝ) - (k : ℝ) / 2) / (100 * (k : ℝ))
  have hden : (100 * (k : ℝ)) ≠ 0 := by positivity
  have hsum_range : (∑ t : Fin k, (t.val : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact sum_range_val_real k (by omega)
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  have hsum_all : (∑ t : Fin k, f t) = f 0 := by
    simp only [f, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hsum_range, Finset.sum_const, hcard,
      nsmul_eq_mul]
    simp
    field_simp [hden]
    ring
  have herase : (∑ t ∈ Finset.univ.erase (0 : Fin k), deltaD k t) =
      ∑ t ∈ Finset.univ.erase (0 : Fin k), f t := by
    apply Finset.sum_congr rfl
    intro t ht
    simp [deltaD, f, (Finset.mem_erase.mp ht).1]
  rw [← Finset.add_sum_erase (Finset.univ) (deltaD k) (Finset.mem_univ (0 : Fin k))]
  rw [show deltaD k (0 : Fin k) = 0 by simp [deltaD], zero_add, herase]
  have hs : (∑ t ∈ Finset.univ.erase (0 : Fin k), f t) = 0 := by
    rw [← Finset.add_sum_erase (Finset.univ) f (Finset.mem_univ (0 : Fin k))] at hsum_all
    linarith
  exact hs


def listJED (k : ℕ) [NeZero k] (t : Fin k) : ℝ :=
  if t = 0 then 301 / 100 else 2 - (101 / 100) / ((k : ℝ) - 1)

def listJD {k : ℕ} [NeZero k] (j : Fin k) (t : Fin k) : Vec k :=
  listJED k t • e j + deltaD k t • u

theorem sum_listJED (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    (∑ t : Fin k, listJED k t) = 2 * (k : ℝ) := by
  have hcard : (Finset.univ.erase (0 : Fin k)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hE0 : listJED k (0 : Fin k) = 301 / 100 := by simp [listJED]
  have hEne : ∀ t ∈ Finset.univ.erase (0 : Fin k),
      listJED k t = 2 - (101 / 100) / ((k : ℝ) - 1) := by
    intro t ht
    simp [listJED, (Finset.mem_erase.mp ht).1]
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [← Finset.add_sum_erase (Finset.univ) (listJED k) (Finset.mem_univ (0 : Fin k)), hE0]
  calc
    301 / 100 + (∑ t ∈ Finset.univ.erase (0 : Fin k), listJED k t)
        = 301 / 100 + ∑ _t ∈ Finset.univ.erase (0 : Fin k),
            (2 - (101 / 100) / ((k : ℝ) - 1)) := by
          congr 1
          apply Finset.sum_congr rfl hEne
    _ = 301 / 100 + ((k - 1 : ℕ) : ℝ) * (2 - (101 / 100) / ((k : ℝ) - 1)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = 2 * (k : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          norm_num
          field_simp [hk1]
          ring

theorem sum_listJD {k : ℕ} [NeZero k] (hk : 2 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    (∑ t : Fin k, listJD j t) = (k : ℝ) • centroid j := by
  have hsumE := sum_listJED k hk
  have hsumU := sum_deltaD k hk
  have hsum : (∑ t : Fin k, listJD j t) =
      (∑ t : Fin k, listJED k t) • e j + (∑ t : Fin k, deltaD k t) • u := by
    simp only [listJD, Finset.sum_add_distrib, Finset.sum_smul]
  rw [hsum, hsumE, hsumU, zero_smul, add_zero, centroid_of_ne hj]
  rw [show (2 * (k : ℝ)) • e j = (k : ℝ) • ((2 : ℝ) • e j) by module]


theorem listJD_zero {k : ℕ} [NeZero k] (j : Fin k) :
    listJD j (0 : Fin k) = ((301 / 100 : ℝ) • e j) := by
  simp [listJD, listJED, deltaD]

theorem abs_deltaD_le {k : ℕ} [NeZero k] {t : Fin k} (ht : t ≠ 0) :
    |deltaD k t| ≤ 1 / 200 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hden : (0 : ℝ) < 100 * (k : ℝ) := by positivity
  rw [deltaD, if_neg ht, abs_div, abs_of_pos hden]
  have hnum : |(t.val : ℝ) - (k : ℝ) / 2| ≤ (k : ℝ) / 2 := by
    rw [abs_le]
    have ht0 : (0 : ℝ) ≤ (t.val : ℝ) := Nat.cast_nonneg _
    have htk : (t.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt t.isLt
    constructor <;> linarith
  have hdiv := div_le_div_of_nonneg_right hnum hden.le
  calc
    |(t.val : ℝ) - (k : ℝ) / 2| / (100 * (k : ℝ)) ≤
        ((k : ℝ) / 2) / (100 * (k : ℝ)) := hdiv
    _ = 1 / 200 := by field_simp [hkpos.ne']; ring

theorem listJD_norm_gt {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) : 101 / 100 < ‖listJD j t‖ := by
  by_cases ht : t = 0
  · rw [ht, listJD_zero, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  · have hE := listJ_scalar_bounds (k := k) hk
    have hEgt : 101 / 100 < listJED k t := by
      rw [show listJED k t = 2 - ((k : ℝ) - 1)⁻¹ * (101 / 100) by
        rw [listJED, if_neg ht, div_eq_mul_inv, mul_comm]]
      exact hE.2
    have hsq : (101 / 100 : ℝ) ^ 2 < ‖listJD j t‖ ^ 2 := by
      rw [show listJD j t = listJED k t • e j + deltaD k t • u by rfl,
        show u (k := k) = e (0 : Fin k) by rfl]
      rw [norm_axis_add_sq j (0 : Fin k) hj]
      nlinarith [sq_nonneg (deltaD k t), hEgt]
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 101 / 100) (norm_nonneg _)).mp
    exact hsq

theorem listJD_ball {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) : ‖listJD j t - centroid j‖ ≤ 101 / 100 := by
  by_cases ht : t = 0
  · rw [ht, listJD_zero, centroid_of_ne hj]
    rw [show ((301 / 100 : ℝ) • e j) - (2 : ℝ) • e j = (101 / 100 : ℝ) • e j by module,
      norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  · have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hcoef : |listJED k t - 2| ≤ 101 / 200 := by
      simp only [listJED, if_neg ht]
      have hinv : ((k : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
        have h2 : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
        simpa using this
      have hnonneg : 0 ≤ ((k : ℝ) - 1)⁻¹ := le_of_lt (inv_pos.mpr hk1)
      have hmul : ((k : ℝ) - 1)⁻¹ * (101 / 100) ≤ (1 / 2) * (101 / 100) :=
        mul_le_mul_of_nonneg_right hinv (by norm_num)
      rw [show (101 / 100) / ((k : ℝ) - 1) =
          (101 / 100) * ((k : ℝ) - 1)⁻¹ by rw [div_eq_mul_inv]]
      rw [show 2 - (101 / 100) * ((k : ℝ) - 1)⁻¹ - 2 =
          -((101 / 100) * ((k : ℝ) - 1)⁻¹) by ring]
      rw [abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hnonneg)]
      nlinarith
    have hdelta : |deltaD k t| ≤ 1 / 200 := abs_deltaD_le ht
    rw [show listJD j t - centroid j =
        (listJED k t - 2) • e j + deltaD k t • u by
      rw [listJD, centroid_of_ne hj]
      module]
    rw [show u (k := k) = e (0 : Fin k) by rfl]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 101 / 100)).mp
    rw [norm_axis_add_sq j (0 : Fin k) hj]
    have hsq1 : (listJED k t - 2) ^ 2 ≤ (101 / 200) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoef 2
    have hsq2 : (deltaD k t) ^ 2 ≤ (1 / 200) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdelta 2
    nlinarith

theorem listJD_injective {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    Function.Injective (listJD j) := by
  intro t s h
  have hdelta : deltaD k t = deltaD k s := by
    have := congrArg (fun v : Vec k => v (0 : Fin k)) h
    simpa [listJD, e, u, EuclideanSpace.single_apply, Ne.symm hj] using this
  have hE : listJED k t = listJED k s := by
    have := congrArg (fun v : Vec k => v j) h
    simpa [listJD, e, u, EuclideanSpace.single_apply, hj] using this
  by_cases ht : t = 0
  · subst t
    by_cases hs : s = 0
    · exact hs.symm
    · have hE0 : listJED k 0 = 301 / 100 := by simp [listJED]
      have hEs : listJED k s = 2 - (101 / 100) / ((k : ℝ) - 1) := by
        simp [listJED, hs]
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hnonneg : 0 ≤ (101 / 100) / ((k : ℝ) - 1) := by positivity
      rw [hE0, hEs] at hE
      linarith
  · by_cases hs : s = 0
    · subst s
      have hE0 : listJED k 0 = 301 / 100 := by simp [listJED]
      have hEt : listJED k t = 2 - (101 / 100) / ((k : ℝ) - 1) := by
        simp [listJED, ht]
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hnonneg : 0 ≤ (101 / 100) / ((k : ℝ) - 1) := by positivity
      rw [hE0, hEt] at hE
      linarith
    · have hdelta' : ((t.val : ℝ) - (k : ℝ) / 2) / (100 * (k : ℝ)) =
          ((s.val : ℝ) - (k : ℝ) / 2) / (100 * (k : ℝ)) := by
        simpa [deltaD, ht, hs] using hdelta
      have hden : (100 * (k : ℝ)) ≠ 0 := by positivity
      have hval : (t.val : ℝ) = (s.val : ℝ) := by
        field_simp [hden] at hdelta'
        linarith
      exact Fin.ext (by exact_mod_cast hval)


/-- The distinct adversarial point for list `j ≠ 0`: slot `0` is at
`(101/100) e_j`, and slot `t ≠ 0` is at
`c_j + (99/(100(k-1))) e_j + deltaD k t • u`. -/
def advPointD {k : ℕ} [NeZero k] (j : Fin k) (t : Fin k) : Vec k :=
  if t = 0 then (101 / 100 : ℝ) • e j
  else centroid j + ((99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j + deltaD k t • u

theorem advPointD_zero {k : ℕ} [NeZero k] (j : Fin k) :
    advPointD j (0 : Fin k) = ((101 / 100 : ℝ) • e j) := by
  simp [advPointD]

theorem advPointD_of_ne {k : ℕ} [NeZero k] {j : Fin k} {t : Fin k} (ht : t ≠ 0) :
    advPointD j t =
      centroid j + ((99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j + deltaD k t • u := by
  simp [advPointD, ht]

theorem advPointD_axis {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0)
    {t : Fin k} (ht : t ≠ 0) :
    advPointD j t =
      (2 + (99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j + deltaD k t • u := by
  rw [advPointD_of_ne ht, centroid_of_ne hj]
  module

theorem advPointD_apply_self {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) (t : Fin k) :
    advPointD j t j =
      if t = 0 then 101 / 100 else 2 + (99 : ℝ) / (100 * ((k : ℝ) - 1)) := by
  by_cases ht : t = 0
  · subst t
    simp [advPointD, e]
  · rw [if_neg ht, advPointD_axis hj ht]
    simp [e, u, EuclideanSpace.single_apply, hj]

theorem advPointD_apply_zero {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) (t : Fin k) :
    advPointD j t (0 : Fin k) = if t = 0 then 0 else deltaD k t := by
  by_cases ht : t = 0
  · subst t
    simp [advPointD, e, Ne.symm hj]
  · rw [if_neg ht, advPointD_axis hj ht]
    simp [e, u, EuclideanSpace.single_apply, Ne.symm hj]

theorem advPointD_apply_other {k : ℕ} [NeZero k] {j i : Fin k} (hj : j ≠ 0)
    (hi : i ≠ 0) (hij : i ≠ j) (t : Fin k) : advPointD j t i = 0 := by
  by_cases ht : t = 0
  · subst t
    simp [advPointD, e, hij]
  · rw [advPointD_axis hj ht]
    simp [e, u, EuclideanSpace.single_apply, hi, hij]

theorem advPointD_norm {k : ℕ} [NeZero k] (j : Fin k) :
    ‖advPointD j (0 : Fin k)‖ = 101 / 100 := by
  rw [advPointD_zero, norm_smul]
  have he : ‖e (k := k) j‖ = 1 := by simp [e]
  rw [he, mul_one, Real.norm_eq_abs]
  norm_num

theorem advPointD_injective {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    Function.Injective (advPointD (k := k) j) := by
  intro t s h
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hpos : 0 < 2 + (99 : ℝ) / (100 * ((k : ℝ) - 1)) := by positivity
  have hgt : (101 / 100 : ℝ) < 2 + (99 : ℝ) / (100 * ((k : ℝ) - 1)) := by
    have hcoef : 0 < (99 : ℝ) / (100 * ((k : ℝ) - 1)) := by positivity
    linarith
  by_cases ht : t = 0
  · subst ht
    by_cases hs : s = 0
    · exact hs.symm
    · have hcoord : advPointD j (0 : Fin k) j = advPointD j s j := by
        simpa using congrArg (fun v : Vec k => v j) h
      rw [advPointD_apply_self hj (0 : Fin k), advPointD_apply_self hj s] at hcoord
      simp [hs] at hcoord
      linarith
  · by_cases hs : s = 0
    · subst hs
      have hcoord : advPointD j t j = advPointD j (0 : Fin k) j := by
        simpa using congrArg (fun v : Vec k => v j) h
      rw [advPointD_apply_self hj t, advPointD_apply_self hj (0 : Fin k)] at hcoord
      simp [ht] at hcoord
      linarith
    · have hdelta : deltaD k t = deltaD k s := by
        have hcoord : advPointD j t (0 : Fin k) = advPointD j s (0 : Fin k) := by
          simpa using congrArg (fun v : Vec k => v (0 : Fin k)) h
        rw [advPointD_apply_zero hj t, advPointD_apply_zero hj s] at hcoord
        simpa [ht, hs] using hcoord
      have hval : (t.val : ℝ) = (s.val : ℝ) := by
        simp only [deltaD, if_neg ht, if_neg hs] at hdelta
        have hden : (100 * (k : ℝ)) ≠ 0 := by positivity
        field_simp [hden] at hdelta
        linarith
      exact Fin.ext (by exact_mod_cast hval)

theorem advPointD_sum {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    (∑ t : Fin k, advPointD j t) = (k : ℝ) • centroid j := by
  classical
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcard : (Finset.univ.erase (0 : Fin k)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum_delta_erase : (∑ t ∈ Finset.univ.erase (0 : Fin k), deltaD k t) = 0 := by
    have h := sum_deltaD k (by omega : 2 ≤ k)
    rw [← Finset.add_sum_erase (Finset.univ) (deltaD k) (Finset.mem_univ (0 : Fin k))] at h
    rw [show deltaD k (0 : Fin k) = 0 by simp [deltaD]] at h
    linarith
  have hsum_erase : (∑ t ∈ Finset.univ.erase (0 : Fin k), advPointD j t) =
      ((k - 1 : ℕ) : ℝ) •
        (centroid j + ((99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j) := by
    calc
      (∑ t ∈ Finset.univ.erase (0 : Fin k), advPointD j t)
          = ∑ t ∈ Finset.univ.erase (0 : Fin k),
              (centroid j + ((99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j + deltaD k t • u) := by
            apply Finset.sum_congr rfl
            intro t ht
            exact advPointD_of_ne (Finset.mem_erase.mp ht).1
      _ = (∑ t ∈ Finset.univ.erase (0 : Fin k),
              (centroid j + ((99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j)) +
            (∑ t ∈ Finset.univ.erase (0 : Fin k), deltaD k t • u) := by
            rw [Finset.sum_add_distrib]
      _ = ((k - 1 : ℕ) : ℝ) •
              (centroid j + ((99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j) +
            (∑ t ∈ Finset.univ.erase (0 : Fin k), deltaD k t) • u := by
            rw [Finset.sum_const, hcard, Nat.cast_smul_eq_nsmul ℝ, Finset.sum_smul]
      _ = ((k - 1 : ℕ) : ℝ) •
              (centroid j + ((99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j) := by
            rw [hsum_delta_erase, zero_smul, add_zero]
  rw [← Finset.add_sum_erase (Finset.univ) (advPointD j) (Finset.mem_univ (0 : Fin k))]
  rw [advPointD_zero, hsum_erase]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hcoef : ((k : ℝ) - 1) * ((99 : ℝ) / (100 * ((k : ℝ) - 1))) = 99 / 100 := by
    field_simp [hk1]
  rw [hcast, centroid_of_ne hj, smul_add, smul_smul, smul_smul, hcoef]
  module

theorem advPointD_ball_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    {t : Fin k} (ht : t ≠ 0) : ‖advPointD j t - centroid j‖ ≤ 1 := by
  rw [advPointD_axis hj ht, centroid_of_ne hj]
  rw [show (2 + (99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j + deltaD k t • u -
      (2 : ℝ) • e j =
      ((99 : ℝ) / (100 * ((k : ℝ) - 1))) • e j + deltaD k t • u by module]
  rw [show u (k := k) = e (0 : Fin k) by rfl]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [norm_axis_add_sq j (0 : Fin k) hj]
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden : (200 : ℝ) ≤ 100 * ((k : ℝ) - 1) := by nlinarith
  have hcoef_le : (99 : ℝ) / (100 * ((k : ℝ) - 1)) ≤ 99 / 200 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
  have hcoef_nonneg : 0 ≤ (99 : ℝ) / (100 * ((k : ℝ) - 1)) := by positivity
  have hsq1 : ((99 : ℝ) / (100 * ((k : ℝ) - 1))) ^ 2 ≤ (99 / 200) ^ 2 :=
    pow_le_pow_left₀ hcoef_nonneg hcoef_le 2
  have hsq2 : (deltaD k t) ^ 2 ≤ (1 / 200) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_deltaD_le ht) 2
  nlinarith

theorem advPointD_ball {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) : ‖advPointD j t - centroid j‖ ≤ 101 / 100 := by
  by_cases ht : t = 0
  · rw [ht, advPointD_zero, centroid_of_ne hj]
    have hx : (101 / 100 : ℝ) • e j - (2 : ℝ) • e j = (-(99 / 100) : ℝ) • e j := by
      rw [← sub_smul]
      norm_num
    rw [hx, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  · exact (advPointD_ball_one hk hj ht).trans (by norm_num)

theorem advPointD_voronoi {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) :
    ∀ i, ‖advPointD j t - centroid j‖ ≤ ‖advPointD j t - centroid i‖ := by
  intro i
  by_cases ht : t = 0
  · rw [ht, advPointD_zero]
    by_cases hij : i = j
    · subst i
      rfl
    · exact axis_voronoi_centroid hj hij (by norm_num : (1 : ℝ) ≤ 101 / 100)
  · exact mem_voronoi_of_inscribed_ball (c := centroid) j 1
      (fun i hi => by simpa using centroid_sep hi) _ (advPointD_ball_one hk hj ht) i

def DD {k : ℕ} [NeZero k] (i : Fin k) (t : Fin k) : Vec k :=
  if i = 0 then list0Point k t else listJD i t

def DavD {k : ℕ} [NeZero k] (j : Fin k) (i : Fin k) (t : Fin k) : Vec k :=
  if i = j then advPointD j t else DD i t

theorem DD_zero {k : ℕ} [NeZero k] (t : Fin k) :
    DD (0 : Fin k) t = list0Point k t := by simp [DD]

theorem DD_of_ne {k : ℕ} [NeZero k] {i : Fin k} (hi : i ≠ 0) (t : Fin k) :
    DD i t = listJD i t := by simp [DD, hi]

theorem DavD_self {k : ℕ} [NeZero k] (j : Fin k) (t : Fin k) :
    DavD j j t = advPointD j t := by simp [DavD]

theorem DavD_of_ne {k : ℕ} [NeZero k] {j i : Fin k} (hij : i ≠ j) (t : Fin k) :
    DavD j i t = DD i t := by simp [DavD, hij]

theorem agreeOnOpened_DavD {k : ℕ} [NeZero k] (j : Fin k) (S : Finset (Fin k))
    (hjS : j ∉ S) : AgreeOnOpened DD (DavD j) S := by
  intro i hiS t
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  rw [DavD_of_ne hij t]

theorem DavD_not_prefixExact {k : ℕ} [NeZero k] (hk : 3 ≤ k) (j : Fin k)
    (S : Finset (Fin k)) (hjS : j ∉ S) :
    ¬ PrefixExact (q := (0 : Vec k)) (DavD j) S := by
  rintro ⟨i, hiS, t, hmin⟩
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  have h_i_gt : 101 / 100 < ‖(0 : Vec k) - DavD j i t‖ := by
    rw [DavD_of_ne hij t, zero_sub, norm_neg]
    by_cases hi0 : i = 0
    · subst i
      rw [DD_zero]
      exact list0_norm_gt hk t
    · rw [DD_of_ne hi0]
      exact listJD_norm_gt hk hi0 t
  have h_adv : ‖(0 : Vec k) - DavD j j (0 : Fin k)‖ = 101 / 100 := by
    rw [DavD_self, zero_sub, norm_neg, advPointD_norm]
  have hle := hmin j (0 : Fin k)
  rw [h_adv] at hle
  linarith

theorem listJD_apply_self {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) (t : Fin k) :
    listJD j t j = listJED k t := by
  simp [listJD, e, u, EuclideanSpace.single_apply, hj]

theorem listJD_apply_zero {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) (t : Fin k) :
    listJD j t (0 : Fin k) = deltaD k t := by
  simp [listJD, e, u, EuclideanSpace.single_apply, Ne.symm hj]

theorem listJD_apply_other {k : ℕ} [NeZero k] {j i : Fin k} (_hj : j ≠ 0)
    (hi : i ≠ 0) (hij : i ≠ j) (t : Fin k) : listJD j t i = 0 := by
  simp [listJD, e, u, EuclideanSpace.single_apply, hi, hij]

theorem listJED_pos {k : ℕ} [NeZero k] (hk : 3 ≤ k) (t : Fin k) :
    0 < listJED k t := by
  by_cases ht : t = 0
  · norm_num [listJED, ht]
  · rw [show listJED k t = 2 - ((k : ℝ) - 1)⁻¹ * (101 / 100) by
      rw [listJED, if_neg ht, div_eq_mul_inv, mul_comm]]
    exact (listJ_scalar_bounds (k := k) hk).1

theorem DD_injective {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    Function.Injective (fun p : Fin k × Fin k => DD p.1 p.2) := by
  intro p q h
  rcases p with ⟨i, t⟩
  rcases q with ⟨l, s⟩
  by_cases hi0 : i = 0
  · by_cases hl0 : l = 0
    · have ht : t = s := by
        apply list0Point_injective (by omega : 2 ≤ k)
        simpa [DD, hi0, hl0] using h
      subst ht hi0 hl0
      rfl
    · have hcoord := congrArg (fun v : Vec k => v l) h
      have hleft : DD i t l = 0 := by
        rw [hi0, DD_zero, list0Point]
        simp [u, e, EuclideanSpace.single_apply, hl0]
      have hright : DD l s l = listJED k s := by
        rw [DD_of_ne hl0, listJD_apply_self hl0]
      change DD i t l = DD l s l at hcoord
      rw [hleft, hright] at hcoord
      have hpos := listJED_pos hk s
      linarith
  · by_cases hl0 : l = 0
    · have hcoord := congrArg (fun v : Vec k => v i) h
      have hleft : DD i t i = listJED k t := by
        rw [DD_of_ne hi0, listJD_apply_self hi0]
      have hright : DD l s i = 0 := by
        rw [hl0, DD_zero, list0Point]
        simp [u, e, EuclideanSpace.single_apply, hi0]
      change DD i t i = DD l s i at hcoord
      rw [hleft, hright] at hcoord
      have hpos := listJED_pos hk t
      linarith
    · by_cases hil : i = l
      · subst hil
        have ht : t = s := by
          apply listJD_injective hk hi0
          simpa [DD, hi0, hl0] using h
        subst ht
        rfl
      · have hcoord := congrArg (fun v : Vec k => v i) h
        have hleft : DD i t i = listJED k t := by
          rw [DD_of_ne hi0, listJD_apply_self hi0]
        have hright : DD l s i = 0 := by
          rw [DD_of_ne hl0, listJD_apply_other hl0 hi0 hil]
        change DD i t i = DD l s i at hcoord
        rw [hleft, hright] at hcoord
        have hpos := listJED_pos hk t
        linarith



theorem listJD_ball_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    {t : Fin k} (ht : t ≠ 0) : ‖listJD j t - centroid j‖ ≤ 1 := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hcoef : |listJED k t - 2| ≤ 101 / 200 := by
    simp only [listJED, if_neg ht]
    have hinv : ((k : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
      simpa using this
    have hnonneg : 0 ≤ ((k : ℝ) - 1)⁻¹ := le_of_lt (inv_pos.mpr hk1)
    have hmul : ((k : ℝ) - 1)⁻¹ * (101 / 100) ≤ (1 / 2) * (101 / 100) :=
      mul_le_mul_of_nonneg_right hinv (by norm_num)
    rw [show (101 / 100) / ((k : ℝ) - 1) =
        (101 / 100) * ((k : ℝ) - 1)⁻¹ by rw [div_eq_mul_inv]]
    rw [show 2 - (101 / 100) * ((k : ℝ) - 1)⁻¹ - 2 =
        -((101 / 100) * ((k : ℝ) - 1)⁻¹) by ring]
    rw [abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hnonneg)]
    nlinarith
  have hdelta : |deltaD k t| ≤ 1 / 200 := abs_deltaD_le ht
  rw [show listJD j t - centroid j =
      (listJED k t - 2) • e j + deltaD k t • u by
    rw [listJD, centroid_of_ne hj]
    module]
  rw [show u (k := k) = e (0 : Fin k) by rfl]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [norm_axis_add_sq j (0 : Fin k) hj]
  have hsq1 : (listJED k t - 2) ^ 2 ≤ (101 / 200) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoef 2
  have hsq2 : (deltaD k t) ^ 2 ≤ (1 / 200) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdelta 2
  nlinarith

theorem listJD_norm_gt_six_fifths {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k}
    (hj : j ≠ 0) (t : Fin k) : (6 / 5 : ℝ) < ‖listJD j t‖ := by
  by_cases ht : t = 0
  · rw [ht, listJD_zero, norm_smul]
    have he : ‖e (k := k) j‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    norm_num
  · have hEgt : (6 / 5 : ℝ) < listJED k t := by
      rw [show listJED k t = 2 - ((k : ℝ) - 1)⁻¹ * (101 / 100) by
        rw [listJED, if_neg ht, div_eq_mul_inv, mul_comm]]
      exact listJ_scalar_gt_six_fifths hk
    have hsq : (6 / 5 : ℝ) ^ 2 < ‖listJD j t‖ ^ 2 := by
      rw [show listJD j t = listJED k t • e j + deltaD k t • u by rfl,
        show u (k := k) = e (0 : Fin k) by rfl]
      rw [norm_axis_add_sq j (0 : Fin k) hj]
      nlinarith [sq_nonneg (deltaD k t), hEgt]
    apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 6 / 5) (norm_nonneg _)).mp
    exact hsq

theorem listJD_voronoi {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) :
    ∀ i, ‖listJD j t - centroid j‖ ≤ ‖listJD j t - centroid i‖ := by
  intro i
  have hsep : ∀ i ≠ j, 2 * (1 : ℝ) ≤ ‖centroid i - centroid j‖ := by
    intro i hi
    simpa using centroid_sep hi
  by_cases ht : t = 0
  · subst t
    rw [listJD_zero]
    by_cases hij : i = j
    · subst i
      rfl
    · exact axis_voronoi_centroid hj hij (by norm_num : (1 : ℝ) ≤ 301 / 100)
  · exact mem_voronoi_of_inscribed_ball (c := centroid) j 1 hsep _
      (listJD_ball_one hk hj ht) i

theorem DD_ball {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    BallRadiusOK (DD (k := k)) (centroid (k := k)) (rhoD (k := k)) := by
  intro i t
  by_cases hi : i = 0
  · subst i
    rw [DD_zero, rhoD, centroid_zero]
    simpa using list0_norm_le_rho0 t
  · rw [DD_of_ne hi, rhoD]
    simp only [if_neg hi]
    exact listJD_ball hk hi t

theorem DD_mean {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    ∀ i, (∑ t : Fin k, DD i t) = (k : ℝ) • centroid i := by
  intro i
  by_cases hi : i = 0
  · subst i
    rw [centroid_zero, smul_zero]
    simpa [DD_zero] using sum_list0Point k
  · rw [show (∑ t, DD i t) = ∑ t, listJD i t by
      apply Finset.sum_congr rfl
      intro t _
      rw [DD_of_ne hi]]
    exact sum_listJD (by omega) hi

theorem DD_voronoi {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    VoronoiListsConsistent (DD (k := k)) (centroid (k := k)) := by
  intro i t i'
  by_cases hi : i = 0
  · subst i
    rw [DD_zero, centroid_zero]
    exact list0_voronoi hk t i'
  · rw [DD_of_ne hi]
    exact listJD_voronoi hk hi t i'

theorem DD_metadata {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    DistinctVoronoiMetadataConsistent (DD (k := k)) (centroid (k := k)) (rhoD (k := k)) :=
  ⟨DD_injective hk, DD_ball hk, DD_mean hk, DD_voronoi hk⟩

theorem not_prefixExact_DD_of_zero_not_mem {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (S : Finset (Fin k)) (h0 : (0 : Fin k) ∉ S) :
    ¬ PrefixExact (q := (0 : Vec k)) (DD (k := k)) S := by
  rintro ⟨i, hiS, t, hmin⟩
  have hi0 : i ≠ 0 := fun h => h0 (h ▸ hiS)
  have hlow : (6 / 5 : ℝ) < ‖(0 : Vec k) - DD i t‖ := by
    rw [zero_sub, norm_neg, DD_of_ne hi0]
    exact listJD_norm_gt_six_fifths hk hi0 t
  have hup : ‖(0 : Vec k) - DD 0 (⟨1, by omega⟩ : Fin k)‖ < 6 / 5 := by
    rw [zero_sub, norm_neg, DD_zero]
    exact list0_z1_norm_lt_six_fifths hk
  have hle := hmin 0 (⟨1, by omega⟩ : Fin k)
  linarith

theorem DD_oracle_exact {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    PrefixExact (q := (0 : Vec k)) DD ({0} : Finset (Fin k)) := by
  let z : Fin k := ⟨1, by omega⟩
  refine ⟨0, by simp, z, ?_⟩
  intro j t
  simp only [zero_sub, norm_neg]
  by_cases hj : j = 0
  · subst j
    rw [DD_zero]
    exact list0_norm_z1_le hk t
  · rw [DD_of_ne hj]
    have hlow := listJD_norm_gt_six_fifths hk hj t
    have hup : ‖list0Point k z‖ < 6 / 5 := by
      simpa [z] using list0_z1_norm_lt_six_fifths hk
    rw [DD_zero]
    linarith

theorem DavD_injective {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    Function.Injective (fun p : Fin k × Fin k => DavD j p.1 p.2) := by
  intro p q h
  rcases p with ⟨i, t⟩
  rcases q with ⟨l, s⟩
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hpos : 0 < 2 + (99 : ℝ) / (100 * ((k : ℝ) - 1)) := by positivity
  by_cases hij : i = j
  · by_cases hlj : l = j
    · have ht : t = s := by
        apply advPointD_injective hk hj
        simpa [DavD, hij, hlj] using h
      subst ht
      rw [hij, hlj]
    · exfalso
      have hcoord := congrArg (fun v : Vec k => v j) h
      have hleft : DavD j i t j =
          (if t = 0 then 101 / 100 else 2 + (99 : ℝ) / (100 * ((k : ℝ) - 1))) := by
        rw [hij, DavD_self]
        exact advPointD_apply_self hj t
      have hright : DavD j l s j = 0 := by
        rw [DavD_of_ne hlj s]
        by_cases hl0 : l = 0
        · rw [hl0, DD_zero]
          simp [list0Point, u, e, EuclideanSpace.single_apply, hj]
        · rw [DD_of_ne hl0, listJD_apply_other hl0 hj (Ne.symm hlj) s]
      change DavD j i t j = DavD j l s j at hcoord
      rw [hleft, hright] at hcoord
      by_cases ht : t = 0
      · simp [ht] at hcoord
      · simp only [ht, if_false] at hcoord
        linarith
  · by_cases hlj : l = j
    · exfalso
      have hcoord := congrArg (fun v : Vec k => v j) h
      have hleft : DavD j i t j = 0 := by
        rw [DavD_of_ne hij t]
        by_cases hi0 : i = 0
        · rw [hi0, DD_zero]
          simp [list0Point, u, e, EuclideanSpace.single_apply, hj]
        · rw [DD_of_ne hi0, listJD_apply_other hi0 hj (Ne.symm hij) t]
      have hright : DavD j l s j =
          (if s = 0 then 101 / 100 else 2 + (99 : ℝ) / (100 * ((k : ℝ) - 1))) := by
        rw [hlj, DavD_self]
        exact advPointD_apply_self hj s
      change DavD j i t j = DavD j l s j at hcoord
      rw [hleft, hright] at hcoord
      by_cases hs : s = 0
      · rw [if_pos hs] at hcoord
        norm_num at hcoord
      · simp only [hs, if_false] at hcoord
        linarith
    · have h' : DD i t = DD l s := by simpa [DavD, hij, hlj] using h
      have hp : (i, t) = (l, s) := DD_injective hk h'
      have hi : i = l := congrArg Prod.fst hp
      have ht : t = s := congrArg Prod.snd hp
      subst hi
      subst ht
      rfl

theorem DavD_metadata {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    DistinctVoronoiMetadataConsistent (DavD j) (centroid (k := k)) (rhoD (k := k)) := by
  refine ⟨DavD_injective hk hj, ?_, ?_, ?_⟩
  · intro i t
    by_cases hij : i = j
    · rw [hij, DavD_self, rhoD]
      simp only [if_neg hj]
      exact advPointD_ball hk hj t
    · rw [DavD_of_ne hij t]
      exact DD_ball hk i t
  · intro i
    by_cases hij : i = j
    · rw [hij]
      rw [show (∑ t, DavD j j t) = ∑ t, advPointD j t by
        apply Finset.sum_congr rfl
        intro t _
        rw [DavD_self]]
      exact advPointD_sum hk hj
    · rw [show (∑ t, DavD j i t) = ∑ t, DD i t by
        apply Finset.sum_congr rfl
        intro t _
        rw [DavD_of_ne hij t]]
      exact DD_mean hk i
  · intro i t i'
    by_cases hij : i = j
    · rw [hij, DavD_self]
      exact advPointD_voronoi hk hj t i'
    · rw [DavD_of_ne hij t]
      exact DD_voronoi hk i t i'

theorem price_of_certainty_exact_must_open_all_distinct {k : ℕ} [NeZero k]
    (hk : 3 ≤ k)
    (R : DistinctVoronoiMetadataRule (d := k) (k := k) (m := k)
      (0 : Vec k) (centroid (k := k)) (rhoD (k := k)))
    (S : Finset (Fin k)) (hstop : R.stop DD S) :
    S = Finset.univ := by
  by_contra hS
  have hproper : ∃ j : Fin k, j ∉ S := by
    by_contra h
    push_neg at h
    exact hS (Finset.eq_univ_of_forall h)
  obtain ⟨j, hjS⟩ := hproper
  by_cases hj0 : j = 0
  · have h0 : (0 : Fin k) ∉ S := by simpa [hj0] using hjS
    exact not_prefixExact_DD_of_zero_not_mem hk S h0
      (R.exactness DD S (DD_metadata hk) hstop)
  · have hstop' : R.stop (DavD j) S :=
      R.agree DD (DavD j) S (DD_metadata hk) (DavD_metadata hk hj0) hstop
        (agreeOnOpened_DavD j S hjS)
    exact DavD_not_prefixExact hk j S hjS
      (R.exactness (DavD j) S (DavD_metadata hk hj0) hstop')

/-- **The fully distinct price-of-certainty instance.**  All `k^2` points are
pairwise distinct, ball radii/exact means/Voronoi consistency hold, the oracle
opens only list `0`, and every exact rule that knows all this metadata must
open all lists. -/
theorem price_of_certainty_distinct {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    Function.Injective (fun p : Fin k × Fin k => DD p.1 p.2) ∧
      BallRadiusOK (DD (k := k)) (centroid (k := k)) (rhoD (k := k)) ∧
      (∀ i, (∑ t : Fin k, DD i t) = (k : ℝ) • centroid i) ∧
      VoronoiListsConsistent (DD (k := k)) (centroid (k := k)) ∧
      PrefixExact (q := (0 : Vec k)) DD ({0} : Finset (Fin k)) ∧
      (∀ (R : DistinctVoronoiMetadataRule (d := k) (k := k) (m := k)
          (0 : Vec k) (centroid (k := k)) (rhoD (k := k)))
        (S : Finset (Fin k)), R.stop DD S → S = Finset.univ) ∧
      (openedWork k (Finset.univ : Finset (Fin k)) : ℝ) /
          (openedWork k ({0} : Finset (Fin k)) : ℝ) = ((k : ℝ) + 1) / 2 :=
  ⟨DD_injective hk, DD_ball hk, DD_mean hk, DD_voronoi hk, DD_oracle_exact hk,
    fun R S hstop => price_of_certainty_exact_must_open_all_distinct hk R S hstop,
    price_of_certainty_work_ratio hk⟩


/-- Mean-, ball-, and Voronoi-preserving adversary realization: a prescribed
Voronoi-cell point can be put into a list with exact mean `c j`, all points in
the ball of radius `ρ`, and all points still in the Voronoi cell of `c j`. -/
theorem exists_voronoi_list_with_mean_and_point {d k m : ℕ} [NeZero m]
    (c : Fin k → Vec d) (j : Fin k) (r_in ρ : ℝ)
    (hsep : ∀ i ≠ j, 2 * r_in ≤ ‖c i - c j‖)
    (hm : 2 ≤ m) (hρr : ρ ≤ ((m : ℝ) - 1) * r_in) (hρ : 0 ≤ ρ) (x : Vec d)
    (hxball : ‖x - c j‖ ≤ ρ) (hxV : ∀ i, ‖x - c j‖ ≤ ‖x - c i‖) :
    ∃ L : Fin m → Vec d,
      L (0 : Fin m) = x ∧ (∑ t : Fin m, L t = (m : ℝ) • c j) ∧
        (∀ t : Fin m, ‖L t - c j‖ ≤ ρ) ∧
        (∀ t : Fin m, ∀ i, ‖L t - c j‖ ≤ ‖L t - c i‖) :=
  ⟨meanPointList (m := m) (c j) x, meanPointList_zero (c j) x,
    meanPointList_sum (c j) x hm,
    meanPointList_radius (c j) x ρ hρ hxball hm,
    meanPointList_mem_voronoi c j r_in ρ hsep hm hρr x hxball hxV⟩

end IndexRecall.Stopping
