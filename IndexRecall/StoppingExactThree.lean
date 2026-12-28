import IndexRecall.StoppingExact

/-! # Instance optimality with exact radii for every list size `m ≠ 2`

`IndexRecall.StoppingExact` proves instance optimality of the ball rule with exact
(attained) radii for lists of size `m ≥ 4`, by realizing any point `x` of the ball
`B(c, ρ)` in a list that keeps mean `c` and a point at distance exactly `ρ`.  Its list
keeps the original extreme point and needs `m ≥ 4` for the balancing points to stay in
the ball.

Here the list is built from `x` itself: with `u = x - c ≠ 0` and `s = ‖u‖ ≤ ρ`, slot
`1` is `c - (ρ/s) u` (distance exactly `ρ`), slot `2` is `c + (ρ/s - 1) u` (distance
`ρ - s`), and the other slots are `c`.  If `x = c`, slots `1, 2` are `z` and `2c - z`
for a point `z` at distance `ρ`.  This works for every `m ≥ 3`, so:

* `safe_prefix_stop_instance_optimal_exact_three`: ball version for `m ≥ 3`, no radius
  condition.
* `safe_prefix_stop_instance_optimal_exact_ne_two`: ball version for every `m ≠ 2`
  (`m = 1` forces `ρ_j = 0` and `x = c_j`; `m = 0` has no attained radius).
* `voronoi_safe_prefix_stop_instance_optimal_exact_three`: Voronoi version for `m ≥ 3`
  when the other centres are at least `2r` from `c_j` and `ρ_j ≤ r`.  For `m = 4` this
  is the condition `2ρ_j ≤ (m-2) r` of `StoppingExact`; for `m ≥ 5` that condition is
  weaker, so the new content is the case `m = 3`.
* `ball_rule_characterization_three`, `voronoi_region_characterization_three`: the
  iff characterizations for `m ≥ 3`.
* `exact_radius_two_counterexample`: for `m = 2` the ball statement is false, with an
  explicit counterexample in `ℝ¹` (a two-point list with mean `c` and attained radius
  `ρ` lies on the sphere `‖x - c‖ = ρ`).
-/

noncomputable section
open scoped InnerProductSpace

namespace IndexRecall.Stopping

/-- Slot `1` of the three-point realization. -/
def realizeOne {d : ℕ} (c x z : Vec d) (ρ : ℝ) : Vec d :=
  if x = c then z else c - (ρ / ‖x - c‖) • (x - c)

/-- Slot `2` of the three-point realization. -/
def realizeTwo {d : ℕ} (c x z : Vec d) (ρ : ℝ) : Vec d :=
  if x = c then c - (z - c) else c + (ρ / ‖x - c‖ - 1) • (x - c)

/-- A list of size `m` with slot `0 = x`, slots `1, 2` from the realization and every
other slot at `c`. -/
def realizeList {d m : ℕ} (c x z : Vec d) (ρ : ℝ) : Fin m → Vec d :=
  fun t => if t.val = 0 then x else if t.val = 1 then realizeOne c x z ρ
    else if t.val = 2 then realizeTwo c x z ρ else c

theorem realize_sum {d : ℕ} (c x z : Vec d) (ρ : ℝ) :
    x + realizeOne c x z ρ + realizeTwo c x z ρ = (3 : ℝ) • c := by
  unfold realizeOne realizeTwo
  split_ifs with h
  · subst h; module
  · module

theorem realizeOne_dist {d : ℕ} (c x z : Vec d) (ρ : ℝ) (hx : ‖x - c‖ ≤ ρ)
    (hz : ‖z - c‖ = ρ) : ‖realizeOne c x z ρ - c‖ = ρ := by
  unfold realizeOne
  split_ifs with h
  · exact hz
  · have hs : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [show c - (ρ / ‖x - c‖) • (x - c) - c = -((ρ / ‖x - c‖) • (x - c)) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hs.le),
      div_mul_cancel₀ _ hs.ne']

theorem realizeTwo_dist {d : ℕ} (c x z : Vec d) (ρ : ℝ) (hx : ‖x - c‖ ≤ ρ)
    (hz : ‖z - c‖ = ρ) : ‖realizeTwo c x z ρ - c‖ ≤ ρ := by
  unfold realizeTwo
  split_ifs with h
  · rw [show c - (z - c) - c = -(z - c) by abel, norm_neg, hz]
  · have hs : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have h1 : 1 ≤ ρ / ‖x - c‖ := (one_le_div hs).mpr hx
    rw [show c + (ρ / ‖x - c‖ - 1) • (x - c) - c = (ρ / ‖x - c‖ - 1) • (x - c) by abel,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), sub_mul,
      div_mul_cancel₀ _ hs.ne', one_mul]
    linarith

theorem realizeList_sum {d m : ℕ} (c x z : Vec d) (ρ : ℝ) (hm : 3 ≤ m) :
    (∑ t : Fin m, realizeList (m := m) c x z ρ t) = (m : ℝ) • c := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin n, realizeList (m := n + 3) c x z ρ i.succ.succ.succ = c := by
    intro i
    simp only [realizeList, Fin.val_succ]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [hrest, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h0 : realizeList (m := n + 3) c x z ρ 0 = x := by simp [realizeList]
  have h1 : realizeList (m := n + 3) c x z ρ (0 : Fin (n + 2)).succ = realizeOne c x z ρ := by
    simp only [realizeList, Fin.val_succ, Fin.val_zero]
    rw [if_neg (by omega), if_pos trivial]
  have h2 : realizeList (m := n + 3) c x z ρ (0 : Fin (n + 1)).succ.succ =
      realizeTwo c x z ρ := by
    simp only [realizeList, Fin.val_succ, Fin.val_zero]
    rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
  rw [h0, h1, h2, ← add_assoc, ← add_assoc, realize_sum, ← Nat.cast_smul_eq_nsmul ℝ n]
  push_cast
  module

theorem realizeList_radius {d m : ℕ} (c x z : Vec d) (ρ : ℝ) (hx : ‖x - c‖ ≤ ρ)
    (hz : ‖z - c‖ = ρ) : ∀ t : Fin m, ‖realizeList (m := m) c x z ρ t - c‖ ≤ ρ := by
  intro t
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hx
  unfold realizeList
  split_ifs
  · exact hx
  · exact (realizeOne_dist c x z ρ hx hz).le
  · exact realizeTwo_dist c x z ρ hx hz
  · simpa using hρ

/-- Slots other than `0` lie within `ρ` of `c`, hence in the Voronoi cell once `ρ ≤ r`. -/
theorem realizeList_mem_voronoi {d k m : ℕ} (c : Fin k → Vec d) (j : Fin k) (r ρ : ℝ)
    (hsep : ∀ i ≠ j, 2 * r ≤ ‖c i - c j‖) (hρr : ρ ≤ r) (x z : Vec d)
    (hx : ‖x - c j‖ ≤ ρ) (hz : ‖z - c j‖ = ρ) (hxV : ∀ i, ‖x - c j‖ ≤ ‖x - c i‖) :
    ∀ t i, ‖realizeList (m := m) (c j) x z ρ t - c j‖ ≤
      ‖realizeList (m := m) (c j) x z ρ t - c i‖ := by
  intro t i
  by_cases h0 : t.val = 0
  · simpa [realizeList, h0] using hxV i
  exact mem_voronoi_of_inscribed_ball c j r hsep _
    ((realizeList_radius (c j) x z ρ hx hz t).trans hρr) i

/-- Replacing list `j` by the realization of `x` keeps exact means and exact radii,
for every `m ≥ 3`. -/
theorem exactMetadata_replace_three {d k m : ℕ} (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (D : Fin k → Fin m → Vec d) (j : Fin k) (x : Vec d) (t0 : Fin m)
    (hmeta : ExactMetadataConsistent D c ρ) (ht0 : ‖D j t0 - c j‖ = ρ j)
    (hm : 3 ≤ m) (hxball : ‖x - c j‖ ≤ ρ j) :
    ExactMetadataConsistent
      (replaceList D j (realizeList (m := m) (c j) x (D j t0) (ρ j))) c ρ := by
  classical
  set L := realizeList (m := m) (c j) x (D j t0) (ρ j)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i t
    by_cases hij : i = j
    · subst hij
      rw [replaceList_self]
      exact realizeList_radius (c i) x _ (ρ i) hxball ht0 t
    · rw [replaceList_of_ne D L hij t]
      exact hmeta.1.1 i t
  · intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨⟨1, by omega⟩, ?_⟩
      rw [replaceList_self]
      simpa [L, realizeList] using realizeOne_dist (c i) x _ (ρ i) hxball ht0
    · obtain ⟨t, ht⟩ := hmeta.1.2 i
      exact ⟨t, by rw [replaceList_of_ne D L hij t]; exact ht⟩
  · intro i
    by_cases hij : i = j
    · subst hij
      simp only [replaceList_self]
      exact realizeList_sum (c i) x _ (ρ i) hm
    · simp only [replaceList_of_ne D L hij]
      exact hmeta.2 i

/-- **Instance optimality of the ball rule, exact radii, `m ≥ 3`.**  A rule told the
exact means and exact radii of lists of size `m ≥ 3` cannot stop while some point of
an unopened ball `B(c_j, ρ_j)` is strictly closer to `q` than the best opened point. -/
theorem safe_prefix_stop_instance_optimal_exact_three {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (R : RuleOn (m := m) q (fun D => ExactMetadataConsistent D c ρ))
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (j : Fin k) (y x : Vec d)
    (hstop : R.stop D S) (hj : j ∉ S) (hmeta : ExactMetadataConsistent D c ρ)
    (hm : 3 ≤ m)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hxball : ‖x - c j‖ ≤ ρ j) (hxlt : ‖q - x‖ < ‖q - y‖) : False := by
  classical
  obtain ⟨t0, ht0⟩ := hmeta.1.2 j
  set L := realizeList (m := m) (c j) x (D j t0) (ρ j)
  have hle := rule_blocks_better_point R D (replaceList D j L) S j y x ⟨0, by omega⟩ hstop
    hmeta (exactMetadata_replace_three c ρ D j x t0 hmeta ht0 hm hxball)
    (agreeOnOpened_replaceList D L hj)
    (by rw [replaceList_self]; simp [L, realizeList]) hbest
  linarith

/-- **Instance optimality with exact radii for every `m ≠ 2`.**  For `m = 1` the class
forces `x = c_j = D j 0`; for `m = 0` no list attains its radius; `m ≥ 3` is
`safe_prefix_stop_instance_optimal_exact_three`.  (`m = 2` is false:
`exact_radius_two_counterexample`.) -/
theorem safe_prefix_stop_instance_optimal_exact_ne_two {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (R : RuleOn (m := m) q (fun D => ExactMetadataConsistent D c ρ))
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (j : Fin k) (y x : Vec d)
    (hstop : R.stop D S) (hj : j ∉ S) (hmeta : ExactMetadataConsistent D c ρ)
    (hm : m ≠ 2)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hxball : ‖x - c j‖ ≤ ρ j) (hxlt : ‖q - x‖ < ‖q - y‖) : False := by
  obtain h0 | h1 | h3 : m = 0 ∨ m = 1 ∨ 3 ≤ m := by omega
  · subst h0
    obtain ⟨t, _⟩ := hmeta.1.2 j
    exact t.elim0
  · subst h1
    obtain ⟨t0, ht0⟩ := hmeta.1.2 j
    have ht : t0 = 0 := Subsingleton.elim _ _
    subst ht
    have hmean : D j 0 = c j := by simpa using hmeta.2 j
    have hρ : ρ j = 0 := by rw [← ht0, hmean, sub_self, norm_zero]
    have hx : x = D j 0 := by
      rw [hρ] at hxball
      rw [hmean]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hxball)
    have hle := rule_blocks_better_point R D D S j y x 0 hstop hmeta hmeta
      (fun _ _ _ => rfl) hx.symm hbest
    linarith
  · exact safe_prefix_stop_instance_optimal_exact_three q c ρ R D S j y x hstop hj hmeta h3
      hbest hxball hxlt

/-- **Instance optimality with Voronoi membership, exact radii, `m ≥ 3`.**  As above for
a rule that also knows every point lies in its own Voronoi cell, provided the other
centres are at least `2 r` from `c_j` and `ρ_j ≤ r`. -/
theorem voronoi_safe_prefix_stop_instance_optimal_exact_three {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (R : RuleOn (m := m) q (fun D => ExactVoronoiMetadataConsistent D c ρ))
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (j : Fin k) (y x : Vec d) (r : ℝ)
    (hstop : R.stop D S) (hj : j ∉ S) (hmeta : ExactVoronoiMetadataConsistent D c ρ)
    (hsep : ∀ i ≠ j, 2 * r ≤ ‖c i - c j‖) (hm : 3 ≤ m) (hρr : ρ j ≤ r)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hxball : ‖x - c j‖ ≤ ρ j) (hxV : ∀ i, ‖x - c j‖ ≤ ‖x - c i‖)
    (hxlt : ‖q - x‖ < ‖q - y‖) : False := by
  classical
  obtain ⟨t0, ht0⟩ := hmeta.1.2 j
  set L := realizeList (m := m) (c j) x (D j t0) (ρ j)
  have hex := exactMetadata_replace_three c ρ D j x t0 ⟨hmeta.1, hmeta.2.1⟩ ht0 hm hxball
  have hvor : VoronoiListsConsistent (replaceList D j L) c := by
    intro i t i'
    by_cases hij : i = j
    · subst hij
      rw [replaceList_self]
      exact realizeList_mem_voronoi c i r (ρ i) hsep hρr x _ hxball ht0 hxV t i'
    · rw [replaceList_of_ne D L hij t]
      exact hmeta.2.2 i t i'
  have hle := rule_blocks_better_point R D (replaceList D j L) S j y x ⟨0, by omega⟩ hstop
    hmeta ⟨hex.1, hex.2, hvor⟩ (agreeOnOpened_replaceList D L hj)
    (by rw [replaceList_self]; simp [L, realizeList]) hbest
  linarith

/-- **The ball rule characterization for `m ≥ 3`.**  Let `y` be a best point of the
opened lists `S` of `D`.  Some exact rule told the exact means and radii stops at `S`
on `D` iff no unopened ball `B(c_j, ρ_j)` has a point strictly closer to `q` than `y`. -/
theorem ball_rule_characterization_three {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (y : Vec d)
    (hmeta : ExactMetadataConsistent D c ρ) (hm : 3 ≤ m)
    (hy : ∃ i ∈ S, ∃ t, D i t = y) (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖) :
    (∃ R : RuleOn (m := m) q (fun D => ExactMetadataConsistent D c ρ), R.stop D S) ↔
      ∀ j ∉ S, ∀ x : Vec d, ‖x - c j‖ ≤ ρ j → ‖q - y‖ ≤ ‖q - x‖ := by
  constructor
  · rintro ⟨R, hR⟩ j hj x hx
    by_contra hlt
    exact safe_prefix_stop_instance_optimal_exact_three q c ρ R D S j y x hR hj hmeta hm
      hbest hx (lt_of_not_ge hlt)
  · intro hsep
    obtain ⟨i0, hi0, t0, hy0⟩ := hy
    refine ⟨stopAt q _ D S (fun D' hP hag => ⟨i0, hi0, t0, ?_⟩), rfl, fun _ _ _ => rfl⟩
    rw [← hag i0 hi0 t0, hy0]
    exact region_safe_stop D' q y S (fun j x => ‖x - c j‖ ≤ ρ j) (fun j t => hP.1.1 j t)
      (fun i hi t => by rw [← hag i hi t]; exact hbest i hi t) hsep

/-- **The sharp Voronoi region for `m ≥ 3`**, when each unopened `c_j` is at least
`2 r_j` from every other centre and `ρ_j ≤ r_j`. -/
theorem voronoi_region_characterization_three {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ) (r : Fin k → ℝ)
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (y : Vec d)
    (hmeta : ExactVoronoiMetadataConsistent D c ρ) (hm : 3 ≤ m)
    (hsep : ∀ j ∉ S, ∀ i ≠ j, 2 * r j ≤ ‖c i - c j‖)
    (hρr : ∀ j ∉ S, ρ j ≤ r j)
    (hy : ∃ i ∈ S, ∃ t, D i t = y) (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖) :
    (∃ R : RuleOn (m := m) q (fun D => ExactVoronoiMetadataConsistent D c ρ), R.stop D S) ↔
      ∀ j ∉ S, ∀ x : Vec d, ‖x - c j‖ ≤ ρ j → (∀ i, ‖x - c j‖ ≤ ‖x - c i‖) →
        ‖q - y‖ ≤ ‖q - x‖ := by
  constructor
  · rintro ⟨R, hR⟩ j hj x hx hxV
    by_contra hlt
    exact voronoi_safe_prefix_stop_instance_optimal_exact_three q c ρ R D S j y x (r j) hR hj
      hmeta (hsep j hj) hm (hρr j hj) hbest hx hxV (lt_of_not_ge hlt)
  · intro hreg
    obtain ⟨i0, hi0, t0, hy0⟩ := hy
    refine ⟨stopAt q _ D S (fun D' hP hag => ⟨i0, hi0, t0, ?_⟩), rfl, fun _ _ _ => rfl⟩
    rw [← hag i0 hi0 t0, hy0]
    exact voronoi_region_safe_stop D' c ρ q y S ⟨hP.1.1, hP.2.1, hP.2.2⟩
      (fun i hi t => by rw [← hag i hi t]; exact hbest i hi t) hreg

/-! ## The statement is false for `m = 2` -/

/-- Unit vector of `ℝ¹`. -/
def e1 : Vec 1 := EuclideanSpace.single 0 1

theorem norm_smul_e1 (a : ℝ) : ‖a • e1‖ = |a| := by
  simp [e1, norm_smul, Real.norm_eq_abs]

/-- Coefficients of the counterexample database: list `0` is `{e, -e}` (mean `0`,
radius `1`), list `1` is `{e/2, 3e/2}` (mean `e`, radius `1/2`). -/
def twoCoef : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![1 / 2, 3 / 2]]

def twoCen : Fin 2 → ℝ := ![0, 1]

def twoD (j t : Fin 2) : Vec 1 := twoCoef j t • e1

def twoC (j : Fin 2) : Vec 1 := twoCen j • e1

def twoRho : Fin 2 → ℝ := ![1, 1 / 2]

/-- In a two-point list with mean `c` and attained radius `ρ`, both points are at
distance exactly `ρ` from `c`. -/
theorem two_point_on_sphere {d k : ℕ} {D : Fin k → Fin 2 → Vec d} {c : Fin k → Vec d}
    {ρ : Fin k → ℝ} (h : ExactMetadataConsistent D c ρ) (j : Fin k) (t : Fin 2) :
    ‖D j t - c j‖ = ρ j := by
  have hsum : D j 0 + D j 1 = (2 : ℝ) • c j := by simpa [Fin.sum_univ_two] using h.2 j
  have h10 : D j 1 - c j = -(D j 0 - c j) := by
    rw [show D j 1 = (2 : ℝ) • c j - D j 0 by rw [← hsum]; abel]
    module
  have heq : ‖D j 1 - c j‖ = ‖D j 0 - c j‖ := by rw [h10, norm_neg]
  obtain ⟨t0, ht0⟩ := h.1.2 j
  have hall : ∀ s : Fin 2, ‖D j s - c j‖ = ‖D j 0 - c j‖ := by
    intro s; fin_cases s
    · rfl
    · exact heq
  rw [hall t, ← hall t0, ht0]

theorem twoD_metadata : ExactMetadataConsistent twoD twoC twoRho := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro j t
    rw [twoD, twoC, ← sub_smul, norm_smul_e1]
    fin_cases j <;> fin_cases t <;> norm_num [twoCoef, twoCen, twoRho]
  · intro j
    refine ⟨0, ?_⟩
    rw [twoD, twoC, ← sub_smul, norm_smul_e1]
    fin_cases j <;> norm_num [twoCoef, twoCen, twoRho]
  · intro j
    simp only [twoD, twoC, ← Finset.sum_smul, smul_smul]
    congr 1
    fin_cases j <;> norm_num [Fin.sum_univ_two, twoCoef, twoCen]

/-- **Instance optimality fails for `m = 2`.**  There is a database of two lists of two
points in `ℝ¹` with exact means and exact radii, an exact rule for that class that
stops after opening list `1` alone, an opened point `y` that is best among opened
points, and a point `x` of the unopened ball `B(c_0, ρ_0)` strictly closer to `q` than
`y`.  (Here `q = c_0 = 0`, `ρ_0 = 1`, `y = e/2`, `x = 0`: every two-point list of the
class is on the sphere of radius `1`, so `y` is a nearest neighbour.) -/
theorem exact_radius_two_counterexample :
    ∃ (q : Vec 1) (c : Fin 2 → Vec 1) (ρ : Fin 2 → ℝ) (D : Fin 2 → Fin 2 → Vec 1)
      (R : RuleOn (m := 2) q (fun D => ExactMetadataConsistent D c ρ))
      (S : Finset (Fin 2)) (j : Fin 2) (y x : Vec 1),
      ExactMetadataConsistent D c ρ ∧ R.stop D S ∧ j ∉ S ∧ (∃ i ∈ S, ∃ t, D i t = y) ∧
        (∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖) ∧ ‖x - c j‖ ≤ ρ j ∧ ‖q - x‖ < ‖q - y‖ := by
  have hlist1 : ∀ t : Fin 2, (1 / 2 : ℝ) ≤ ‖(0 : Vec 1) - twoD 1 t‖ := by
    intro t
    rw [zero_sub, norm_neg, twoD, norm_smul_e1]
    fin_cases t <;> norm_num [twoCoef]
  have hex : ∀ D', ExactMetadataConsistent D' twoC twoRho → AgreeOnOpened twoD D' {1} →
      PrefixExact (0 : Vec 1) D' {1} := by
    intro D' hP hag
    refine ⟨1, by simp, 0, ?_⟩
    have hy : D' 1 0 = twoD 1 0 := (hag 1 (by simp) 0).symm
    have hy' : ‖(0 : Vec 1) - D' 1 0‖ = 1 / 2 := by
      rw [hy, zero_sub, norm_neg, twoD, norm_smul_e1]
      norm_num [twoCoef]
    rw [hy']
    intro i s
    fin_cases i
    · have hs := two_point_on_sphere hP 0 s
      simp only [twoC, twoCen, twoRho, Matrix.cons_val_zero, zero_smul,
        sub_zero] at hs
      simp only [Fin.zero_eta]
      rw [zero_sub, norm_neg, hs]
      norm_num
    · have : D' 1 s = twoD 1 s := (hag 1 (by simp) s).symm
      simp only [Fin.mk_one]
      rw [this]
      exact hlist1 s
  refine ⟨0, twoC, twoRho, twoD, stopAt 0 _ twoD {1} hex, {1}, 0, twoD 1 0, 0,
    twoD_metadata, ⟨rfl, fun _ _ _ => rfl⟩, by simp, ⟨1, by simp, 0, rfl⟩, ?_, ?_, ?_⟩
  · intro i hi t
    have hi1 : i = 1 := by simpa using hi
    subst hi1
    have hy : ‖(0 : Vec 1) - twoD 1 0‖ = 1 / 2 := by
      rw [zero_sub, norm_neg, twoD, norm_smul_e1]
      norm_num [twoCoef]
    rw [hy]
    exact hlist1 t
  · norm_num [twoC, twoCen, twoRho]
  · have hy : ‖(0 : Vec 1) - twoD 1 0‖ = 1 / 2 := by
      rw [zero_sub, norm_neg, twoD, norm_smul_e1]
      norm_num [twoCoef]
    rw [hy, sub_zero, norm_zero]
    norm_num

end IndexRecall.Stopping
