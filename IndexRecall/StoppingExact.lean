import IndexRecall.Stopping

/-! # Per-query stopping with exact (attained) radii

`IndexRecall.Stopping` lets a rule know an upper bound `ρ j` on the radius of each
list.  This file proves the stopping results when the rule knows the *exact* radius
`ρ j = max_t ‖D j t - c j‖` (the bound is attained), which is the strongest form.

* `RuleOn q P`: one rule structure for every metadata class `P`.  A rule that is
  told more is required to be exact on a smaller class, so a must-open theorem for
  the strongest class covers every weaker class (`RuleOn.restrict`).
* `safe_prefix_stop_instance_optimal_exact` and its Voronoi version: instance
  optimality of the ball rule with exact radii, for lists of size `m ≥ 4`.  (With
  exact radii it fails for `m = 2`: a two-point list with mean `c` and attained
  radius `ρ` lies on the sphere `‖x - c‖ = ρ`.)
* `ball_rule_characterization`, `voronoi_region_characterization`: an exact rule can
  stop at `S` iff no unopened `B(c_j, ρ_j)` (resp. `V_j ∩ B(c_j, ρ_j)`) meets the open
  ball `B(q, ‖q - y‖)` around the query.
* `price_of_certainty_exact`: on one database `DD` of `k²` distinct points in `ℝ^k`,
  with exact means, exact radii and Voronoi membership, every exact rule opens all
  `k` lists while list `0` already contains the answer; `price_of_certainty_exact_top`
  is the top-`n` version for `1 ≤ n ≤ k - 1`.
* `spherical_cap_inner_bound_cases`, `spherical_cap_bound_attained`: the cap bound with
  both cases of the angle hypothesis, and its attainment.
-/

noncomputable section
open scoped InnerProductSpace

namespace IndexRecall.Stopping

/-! ## Exact radii and one rule structure for every metadata class -/

/-- `ρ j` is the exact bounding radius of list `j`: every point lies within `ρ j` of
`c j`, and some point lies at distance exactly `ρ j`. -/
def BallRadiusExact {d k m : ℕ} (D : Fin k → Fin m → Vec d) (c : Fin k → Vec d)
    (ρ : Fin k → ℝ) : Prop :=
  BallRadiusOK D c ρ ∧ ∀ j, ∃ t, ‖D j t - c j‖ = ρ j

/-- Exact means and exact radii. -/
def ExactMetadataConsistent {d k m : ℕ} (D : Fin k → Fin m → Vec d) (c : Fin k → Vec d)
    (ρ : Fin k → ℝ) : Prop :=
  BallRadiusExact D c ρ ∧ MeansOK D c

/-- Exact means, exact radii and Voronoi membership. -/
def ExactVoronoiMetadataConsistent {d k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) : Prop :=
  BallRadiusExact D c ρ ∧ MeansOK D c ∧ VoronoiListsConsistent D c

/-- The strongest class used: exact metadata, Voronoi membership, and all `k * m`
points pairwise distinct. -/
def DistinctExactVoronoiMetadataConsistent {d k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) : Prop :=
  Function.Injective (fun p : Fin k × Fin m => D p.1 p.2) ∧
    ExactVoronoiMetadataConsistent D c ρ

/-- A stopping rule promised that the database lies in the class `P`.  Its decision
depends only on the opened lists among databases of the class, and it must be exact
(the opened lists contain a nearest neighbour) on every database of the class. -/
structure RuleOn {d k m : ℕ} (q : Vec d) (P : (Fin k → Fin m → Vec d) → Prop) where
  stop : (Fin k → Fin m → Vec d) → Finset (Fin k) → Prop
  agree : ∀ D D' S, P D → P D' → stop D S → AgreeOnOpened D D' S → stop D' S
  exactness : ∀ D S, P D → stop D S → PrefixExact q D S

/-- A rule exact on a class `P` is a rule on every subclass `P'`: knowing more
metadata only shrinks the class. -/
def RuleOn.restrict {d k m : ℕ} {q : Vec d} {P P' : (Fin k → Fin m → Vec d) → Prop}
    (R : RuleOn q P) (h : ∀ D, P' D → P D) : RuleOn q P' where
  stop := R.stop
  agree D D' S hD hD' := R.agree D D' S (h D hD) (h D' hD')
  exactness D S hD := R.exactness D S (h D hD)

/-- The three rule structures of `IndexRecall.Stopping` are `RuleOn` at their classes. -/
def MetadataRule.toRuleOn {d k m : ℕ} {q : Vec d} {c : Fin k → Vec d} {ρ : Fin k → ℝ}
    (R : MetadataRule (m := m) q c ρ) : RuleOn (m := m) q (fun D => MetadataConsistent D c ρ) :=
  ⟨R.stop, R.agree, R.exactness⟩

def VoronoiMetadataRule.toRuleOn {d k m : ℕ} {q : Vec d} {c : Fin k → Vec d}
    {ρ : Fin k → ℝ} (R : VoronoiMetadataRule (m := m) q c ρ) :
    RuleOn (m := m) q (fun D => VoronoiMetadataConsistent D c ρ) :=
  ⟨R.stop, R.agree, R.exactness⟩

def DistinctVoronoiMetadataRule.toRuleOn {d k m : ℕ} {q : Vec d} {c : Fin k → Vec d}
    {ρ : Fin k → ℝ} (R : DistinctVoronoiMetadataRule (m := m) q c ρ) :
    RuleOn (m := m) q (fun D => DistinctVoronoiMetadataConsistent D c ρ) :=
  ⟨R.stop, R.agree, R.exactness⟩

/-- The strongest class lies inside each of the weaker classes. -/
theorem DistinctExactVoronoiMetadataConsistent.weaken {d k m : ℕ}
    {D : Fin k → Fin m → Vec d} {c : Fin k → Vec d} {ρ : Fin k → ℝ}
    (h : DistinctExactVoronoiMetadataConsistent D c ρ) :
    ExactVoronoiMetadataConsistent D c ρ ∧ ExactMetadataConsistent D c ρ ∧
      DistinctVoronoiMetadataConsistent D c ρ ∧ VoronoiMetadataConsistent D c ρ ∧
      MetadataConsistent D c ρ :=
  ⟨h.2, ⟨h.2.1, h.2.2.1⟩, ⟨h.1, h.2.1.1, h.2.2.1, h.2.2.2⟩,
    ⟨h.2.1.1, h.2.2.1, h.2.2.2⟩, ⟨h.2.1.1, h.2.2.1⟩⟩

/-! ## A mean-preserving list that keeps a point at the exact radius -/

/-- Slot `0` holds `x`, slot `1` holds `z` (in the theorems a point at distance exactly
`ρ` from `c`), and the other `m - 2` slots balance the mean. -/
def meanTwoPointList {d m : ℕ} (c x z : Vec d) : Fin m → Vec d :=
  fun t => if t.val = 0 then x else if t.val = 1 then z
    else c - (((m : ℝ) - 2)⁻¹) • ((x - c) + (z - c))

theorem meanTwoPointList_sum {d m : ℕ} (c x z : Vec d) (hm : 3 ≤ m) :
    (∑ t : Fin m, meanTwoPointList (m := m) c x z t) = (m : ℝ) • c := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin n, meanTwoPointList (m := n + 2) c x z i.succ.succ =
      c - ((n : ℝ)⁻¹) • ((x - c) + (z - c)) := by
    intro i
    simp only [meanTwoPointList, Fin.val_succ]
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast
    ring_nf
  simp only [hrest, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h0 : meanTwoPointList (m := n + 2) c x z 0 = x := by simp [meanTwoPointList]
  have h1 : meanTwoPointList (m := n + 2) c x z (0 : Fin (n + 1)).succ = z := by
    simp [meanTwoPointList]
  rw [h0, h1, ← Nat.cast_smul_eq_nsmul ℝ n, smul_sub, smul_smul, mul_inv_cancel₀ hn, one_smul]
  push_cast
  module

/-- The balancing points lie within `2ρ/(m-2)` of `c`, hence within `ρ` once `m ≥ 4`. -/
theorem meanTwoPointList_balance_dist {d m : ℕ} (c x z : Vec d) (ρ : ℝ)
    (hx : ‖x - c‖ ≤ ρ) (hz : ‖z - c‖ ≤ ρ) (hm : 3 ≤ m) (t : Fin m) (h0 : t.val ≠ 0)
    (h1 : t.val ≠ 1) :
    ‖meanTwoPointList (m := m) c x z t - c‖ ≤ ((m : ℝ) - 2)⁻¹ * (2 * ρ) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcoef : 0 ≤ ((m : ℝ) - 2)⁻¹ := inv_nonneg.mpr (by linarith)
  have hv : meanTwoPointList (m := m) c x z t - c =
      -(((m : ℝ) - 2)⁻¹ • ((x - c) + (z - c))) := by
    simp only [meanTwoPointList, if_neg h0, if_neg h1]
    abel
  rw [hv, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
  apply mul_le_mul_of_nonneg_left _ hcoef
  calc ‖(x - c) + (z - c)‖ ≤ ‖x - c‖ + ‖z - c‖ := norm_add_le _ _
    _ ≤ 2 * ρ := by linarith

theorem meanTwoPointList_radius {d m : ℕ} (c x z : Vec d) (ρ : ℝ)
    (hx : ‖x - c‖ ≤ ρ) (hz : ‖z - c‖ ≤ ρ) (hm : 4 ≤ m) :
    ∀ t : Fin m, ‖meanTwoPointList (m := m) c x z t - c‖ ≤ ρ := by
  intro t
  by_cases h0 : t.val = 0
  · simpa [meanTwoPointList, h0] using hx
  by_cases h1 : t.val = 1
  · simpa [meanTwoPointList, h1] using hz
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hx
  have hmR : (2 : ℝ) ≤ (m : ℝ) - 2 := by
    have : (4 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hinv : ((m : ℝ) - 2)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    exact hmR
  refine (meanTwoPointList_balance_dist c x z ρ hx hz (by omega) t h0 h1).trans ?_
  nlinarith

theorem meanTwoPointList_mem_voronoi {d k m : ℕ} (c : Fin k → Vec d) (j : Fin k)
    (r_in ρ : ℝ) (hsep : ∀ i ≠ j, 2 * r_in ≤ ‖c i - c j‖) (hm : 3 ≤ m)
    (hρr : 2 * ρ ≤ ((m : ℝ) - 2) * r_in) (x z : Vec d)
    (hx : ‖x - c j‖ ≤ ρ) (hz : ‖z - c j‖ ≤ ρ)
    (hxV : ∀ i, ‖x - c j‖ ≤ ‖x - c i‖) (hzV : ∀ i, ‖z - c j‖ ≤ ‖z - c i‖) :
    ∀ t i, ‖meanTwoPointList (m := m) (c j) x z t - c j‖ ≤
      ‖meanTwoPointList (m := m) (c j) x z t - c i‖ := by
  intro t i
  by_cases h0 : t.val = 0
  · simpa [meanTwoPointList, h0] using hxV i
  by_cases h1 : t.val = 1
  · simpa [meanTwoPointList, h1] using hzV i
  have hmR : (1 : ℝ) ≤ (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hdist := meanTwoPointList_balance_dist (c j) x z ρ hx hz hm t h0 h1
  have hle : ((m : ℝ) - 2)⁻¹ * (2 * ρ) ≤ r_in := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  exact mem_voronoi_of_inscribed_ball c j r_in hsep _ (hdist.trans hle) i

/-- Replacing list `j` by `meanTwoPointList (c j) x (D j t₀)`, where `t₀` attains the
radius of list `j`, keeps exact means and exact radii (for `m ≥ 4`). -/
theorem exactMetadata_replace {d k m : ℕ} (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (D : Fin k → Fin m → Vec d) (j : Fin k) (x : Vec d) (t0 : Fin m)
    (hmeta : ExactMetadataConsistent D c ρ) (ht0 : ‖D j t0 - c j‖ = ρ j)
    (hm : 4 ≤ m) (hxball : ‖x - c j‖ ≤ ρ j) :
    ExactMetadataConsistent
      (replaceList D j (meanTwoPointList (m := m) (c j) x (D j t0))) c ρ := by
  classical
  set L := meanTwoPointList (m := m) (c j) x (D j t0)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i t
    by_cases hij : i = j
    · subst hij
      rw [replaceList_self]
      exact meanTwoPointList_radius (c i) x _ (ρ i) hxball ht0.le hm t
    · rw [replaceList_of_ne D L hij t]
      exact hmeta.1.1 i t
  · intro i
    by_cases hij : i = j
    · subst hij
      refine ⟨⟨1, by omega⟩, ?_⟩
      rw [replaceList_self]
      simpa [L, meanTwoPointList] using ht0
    · obtain ⟨t, ht⟩ := hmeta.1.2 i
      exact ⟨t, by rw [replaceList_of_ne D L hij t]; exact ht⟩
  · intro i
    by_cases hij : i = j
    · subst hij
      simp only [replaceList_self]
      exact meanTwoPointList_sum (c i) x _ (by omega)
    · simp only [replaceList_of_ne D L hij]
      exact hmeta.2 i

/-! ## Instance optimality with exact radii -/

/-- Tail shared by the instance-optimality proofs: if a rule on a class stops at `S`
on `D`, and a database `D'` of the class agrees with `D` on `S` and puts `x` in an
unopened list, then `x` is not strictly better than the best opened point. -/
theorem rule_blocks_better_point {d k m : ℕ} {q : Vec d}
    {P : (Fin k → Fin m → Vec d) → Prop} (R : RuleOn q P)
    (D D' : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (j : Fin k) (y x : Vec d)
    (t' : Fin m) (hstop : R.stop D S) (hP : P D) (hP' : P D')
    (hagree : AgreeOnOpened D D' S) (hx : D' j t' = x)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖) : ‖q - y‖ ≤ ‖q - x‖ := by
  obtain ⟨i, hiS, t, hmin⟩ := R.exactness D' S hP' (R.agree D D' S hP hP' hstop hagree)
  have h0 := hmin j t'
  rw [← hagree i hiS t, hx] at h0
  exact (hbest i hiS t).trans h0

/-- **Instance optimality of the ball rule, exact radii.**  A rule told the exact
means and exact radii of lists of size `m ≥ 4` cannot stop while some point of an
unopened ball `B(c_j, ρ_j)` is strictly closer to `q` than the best opened point. -/
theorem safe_prefix_stop_instance_optimal_exact {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (R : RuleOn (m := m) q (fun D => ExactMetadataConsistent D c ρ))
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (j : Fin k) (y x : Vec d)
    (hstop : R.stop D S) (hj : j ∉ S) (hmeta : ExactMetadataConsistent D c ρ)
    (hm : 4 ≤ m)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hxball : ‖x - c j‖ ≤ ρ j) (hxlt : ‖q - x‖ < ‖q - y‖) : False := by
  classical
  obtain ⟨t0, ht0⟩ := hmeta.1.2 j
  set L := meanTwoPointList (m := m) (c j) x (D j t0)
  have hle := rule_blocks_better_point R D (replaceList D j L) S j y x ⟨0, by omega⟩ hstop
    hmeta (exactMetadata_replace c ρ D j x t0 hmeta ht0 hm hxball)
    (agreeOnOpened_replaceList D L hj)
    (by rw [replaceList_self]; simp [L, meanTwoPointList]) hbest
  linarith

/-- **Instance optimality with Voronoi membership, exact radii.**  Same as above for
a rule that also knows every point lies in its own Voronoi cell, provided the
centres around `c_j` are `2 r_in` apart and `2 ρ_j ≤ (m - 2) r_in`. -/
theorem voronoi_safe_prefix_stop_instance_optimal_exact {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (R : RuleOn (m := m) q (fun D => ExactVoronoiMetadataConsistent D c ρ))
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (j : Fin k) (y x : Vec d) (r_in : ℝ)
    (hstop : R.stop D S) (hj : j ∉ S) (hmeta : ExactVoronoiMetadataConsistent D c ρ)
    (hsep : ∀ i ≠ j, 2 * r_in ≤ ‖c i - c j‖) (hm : 4 ≤ m)
    (hρr : 2 * ρ j ≤ ((m : ℝ) - 2) * r_in)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hxball : ‖x - c j‖ ≤ ρ j) (hxV : ∀ i, ‖x - c j‖ ≤ ‖x - c i‖)
    (hxlt : ‖q - x‖ < ‖q - y‖) : False := by
  classical
  obtain ⟨t0, ht0⟩ := hmeta.1.2 j
  set L := meanTwoPointList (m := m) (c j) x (D j t0)
  have hex := exactMetadata_replace c ρ D j x t0 ⟨hmeta.1, hmeta.2.1⟩ ht0 hm hxball
  have hvor : VoronoiListsConsistent (replaceList D j L) c := by
    intro i t i'
    by_cases hij : i = j
    · subst hij
      rw [replaceList_self]
      exact meanTwoPointList_mem_voronoi c i r_in (ρ i) hsep (by omega) hρr x _ hxball
        ht0.le hxV (hmeta.2.2 i t0) t i'
    · rw [replaceList_of_ne D L hij t]
      exact hmeta.2.2 i t i'
  have hle := rule_blocks_better_point R D (replaceList D j L) S j y x ⟨0, by omega⟩ hstop
    hmeta ⟨hex.1, hex.2, hvor⟩ (agreeOnOpened_replaceList D L hj)
    (by rw [replaceList_self]; simp [L, meanTwoPointList]) hbest
  linarith

/-- Lower-bound form: with exact radii, a rule cannot stop while an unopened list's
L2 lower bound `‖q - c_j‖ - ρ_j` is strictly below the best opened distance. -/
theorem safe_prefix_stop_instance_optimal_exact_of_lower_bound {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (R : RuleOn (m := m) q (fun D => ExactMetadataConsistent D c ρ))
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (j : Fin k) (y : Vec d)
    (hstop : R.stop D S) (hj : j ∉ S) (hmeta : ExactMetadataConsistent D c ρ)
    (hm : 4 ≤ m)
    (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖) (hbestpos : 0 < ‖q - y‖)
    (hbad : l2LowerBound q c ρ j < ‖q - y‖) : False := by
  obtain ⟨t0, ht0⟩ := hmeta.1.2 j
  have hρ : 0 ≤ ρ j := ht0 ▸ norm_nonneg _
  obtain ⟨x, hxball, hxlt⟩ :=
    exists_ball_point_lt q (c j) (ρ j) ‖q - y‖ hρ hbestpos (by simpa [l2LowerBound] using hbad)
  exact safe_prefix_stop_instance_optimal_exact q c ρ R D S j y x hstop hj hmeta hm hbest
    hxball hxlt

/-! ## The sharp regions: exactly when an exact rule may stop -/

/-- The rule that stops exactly at `S` on databases agreeing with `D` on `S`. -/
def stopAt {d k m : ℕ} (q : Vec d) (P : (Fin k → Fin m → Vec d) → Prop)
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k))
    (hex : ∀ D', P D' → AgreeOnOpened D D' S → PrefixExact q D' S) : RuleOn q P where
  stop D' S' := S' = S ∧ AgreeOnOpened D D' S
  agree D' D'' S' _ _ h h' := by
    obtain ⟨rfl, h1⟩ := h
    exact ⟨rfl, fun i hi t => (h1 i hi t).trans (h' i hi t)⟩
  exactness D' S' hP h := by
    obtain ⟨rfl, h1⟩ := h
    exact hex D' hP h1

/-- Sufficiency for any class whose members keep their points in the region `Reg j`:
if no point of an unopened region is strictly closer than the best opened point `y`,
stopping is exact. -/
theorem region_safe_stop {d k m : ℕ} (D : Fin k → Fin m → Vec d) (q y : Vec d)
    (S : Finset (Fin k)) (Reg : Fin k → Vec d → Prop) (hreg : ∀ j t, Reg j (D j t))
    (hbest : ∀ j ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D j t‖)
    (hsep : ∀ j ∉ S, ∀ x, Reg j x → ‖q - y‖ ≤ ‖q - x‖) :
    ∀ j t, ‖q - y‖ ≤ ‖q - D j t‖ := by
  intro j t
  by_cases hj : j ∈ S
  · exact hbest j hj t
  · exact hsep j hj (D j t) (hreg j t)

/-- Voronoi-aware soundness: if no unopened `V_j ∩ B(c_j, ρ_j)` meets the open ball
`B(q, ‖q - y‖)`, stopping is exact.  The ball bound and the bisector bound are two
sufficient conditions for `hsep`. -/
theorem voronoi_region_safe_stop {d k m : ℕ} (D : Fin k → Fin m → Vec d)
    (c : Fin k → Vec d) (ρ : Fin k → ℝ) (q y : Vec d) (S : Finset (Fin k))
    (hmeta : VoronoiMetadataConsistent D c ρ)
    (hbest : ∀ j ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D j t‖)
    (hsep : ∀ j ∉ S, ∀ x : Vec d, ‖x - c j‖ ≤ ρ j → (∀ i, ‖x - c j‖ ≤ ‖x - c i‖) →
      ‖q - y‖ ≤ ‖q - x‖) :
    ∀ j t, ‖q - y‖ ≤ ‖q - D j t‖ :=
  region_safe_stop D q y S (fun j x => ‖x - c j‖ ≤ ρ j ∧ ∀ i, ‖x - c j‖ ≤ ‖x - c i‖)
    (fun j t => ⟨hmeta.1 j t, hmeta.2.2 j t⟩) hbest (fun j hj x hx => hsep j hj x hx.1 hx.2)

/-- **The ball rule is exactly what a rule with exact means and radii can use.**
Let `y` be a best point of the opened lists `S` of `D` (lists of size `m ≥ 4`).  Some
exact rule told the exact means and radii stops at `S` on `D` iff no unopened ball
`B(c_j, ρ_j)` has a point strictly closer to `q` than `y`. -/
theorem ball_rule_characterization {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ)
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (y : Vec d)
    (hmeta : ExactMetadataConsistent D c ρ) (hm : 4 ≤ m)
    (hy : ∃ i ∈ S, ∃ t, D i t = y) (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖) :
    (∃ R : RuleOn (m := m) q (fun D => ExactMetadataConsistent D c ρ), R.stop D S) ↔
      ∀ j ∉ S, ∀ x : Vec d, ‖x - c j‖ ≤ ρ j → ‖q - y‖ ≤ ‖q - x‖ := by
  constructor
  · rintro ⟨R, hR⟩ j hj x hx
    by_contra hlt
    exact safe_prefix_stop_instance_optimal_exact q c ρ R D S j y x hR hj hmeta hm hbest hx
      (lt_of_not_ge hlt)
  · intro hsep
    obtain ⟨i0, hi0, t0, hy0⟩ := hy
    refine ⟨stopAt q _ D S (fun D' hP hag => ⟨i0, hi0, t0, ?_⟩), rfl, fun _ _ _ => rfl⟩
    rw [← hag i0 hi0 t0, hy0]
    exact region_safe_stop D' q y S (fun j x => ‖x - c j‖ ≤ ρ j) (fun j t => hP.1.1 j t)
      (fun i hi t => by rw [← hag i hi t]; exact hbest i hi t) hsep

/-- **The sharp Voronoi-aware region.**  For a rule told exact means, exact radii and
Voronoi membership, with `c_j` at least `2 r_in j` from every other centre and
`2 ρ_j ≤ (m - 2) r_in j` for each unopened `j`: some exact rule stops at `S` on `D`
iff no unopened `V_j ∩ B(c_j, ρ_j)` has a point strictly closer to `q` than `y`. -/
theorem voronoi_region_characterization {d k m : ℕ}
    (q : Vec d) (c : Fin k → Vec d) (ρ : Fin k → ℝ) (r_in : Fin k → ℝ)
    (D : Fin k → Fin m → Vec d) (S : Finset (Fin k)) (y : Vec d)
    (hmeta : ExactVoronoiMetadataConsistent D c ρ) (hm : 4 ≤ m)
    (hsep : ∀ j ∉ S, ∀ i ≠ j, 2 * r_in j ≤ ‖c i - c j‖)
    (hρr : ∀ j ∉ S, 2 * ρ j ≤ ((m : ℝ) - 2) * r_in j)
    (hy : ∃ i ∈ S, ∃ t, D i t = y) (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖) :
    (∃ R : RuleOn (m := m) q (fun D => ExactVoronoiMetadataConsistent D c ρ), R.stop D S) ↔
      ∀ j ∉ S, ∀ x : Vec d, ‖x - c j‖ ≤ ρ j → (∀ i, ‖x - c j‖ ≤ ‖x - c i‖) →
        ‖q - y‖ ≤ ‖q - x‖ := by
  constructor
  · rintro ⟨R, hR⟩ j hj x hx hxV
    by_contra hlt
    exact voronoi_safe_prefix_stop_instance_optimal_exact q c ρ R D S j y x (r_in j) hR hj
      hmeta (hsep j hj) hm (hρr j hj) hbest hx hxV (lt_of_not_ge hlt)
  · intro hreg
    obtain ⟨i0, hi0, t0, hy0⟩ := hy
    refine ⟨stopAt q _ D S (fun D' hP hag => ⟨i0, hi0, t0, ?_⟩), rfl, fun _ _ _ => rfl⟩
    rw [← hag i0 hi0 t0, hy0]
    exact voronoi_region_safe_stop D' c ρ q y S ⟨hP.1.1, hP.2.1, hP.2.2⟩
      (fun i hi t => by rw [← hag i hi t]; exact hbest i hi t) hreg

/-- The bisector bound is a computable relaxation of the Voronoi region: if the
squared-distance advantage of `c_j` over some `c_i ≠ c_j` at `q` is at least
`2 ‖c_j - c_i‖ ‖q - y‖`, no point of `V_j` is strictly closer to `q` than `y`. -/
theorem bisector_imp_region {d k : ℕ} (c : Fin k → Vec d) (q y : Vec d) (j i : Fin k)
    (hne : c j ≠ c i)
    (hcut : 2 * ‖c j - c i‖ * ‖q - y‖ ≤ ‖q - c j‖ ^ 2 - ‖q - c i‖ ^ 2) :
    ∀ x : Vec d, (∀ i', ‖x - c j‖ ≤ ‖x - c i'‖) → ‖q - y‖ ≤ ‖q - x‖ := by
  intro x hV
  have h := voronoi_bisector_lower_bound q (c i) (c j) x (hV i)
  have hpos : 0 < ‖c j - c i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-! ## Price of certainty with exact radii

The database `DD` of `IndexRecall.Stopping` already attains its radii.  The new
adversarial list `j ≠ 0` keeps the attained radius `1.01` of list `j`:
slot `0` is `1.01 e_j` (the new nearest neighbour of `q = 0`), slot `1` is `3.01 e_j`
(at distance exactly `1.01` from `c_j = 2 e_j`), and slots `2, …, k-1` are
`(2 - 0.02/(k-2)) e_j + δ₂(t) u`, which balance the mean; `δ₂` sums to zero and
separates them. -/

/-- `e_j` coefficient of slot `t` of the adversarial list. -/
def advCoef (k : ℕ) (t : Fin k) : ℝ :=
  if t.val = 0 then 101 / 100 else if t.val = 1 then 301 / 100
    else 2 - (1 / 50) / ((k : ℝ) - 2)

/-- `u` coefficient of slot `t` of the adversarial list. -/
def delta2 (k : ℕ) (t : Fin k) : ℝ :=
  if t.val < 2 then 0 else ((t.val : ℝ) - ((k : ℝ) + 1) / 2) / (100 * (k : ℝ))

/-- The adversarial list `j ≠ 0`, exact-radius version. -/
def advPointE {k : ℕ} [NeZero k] (j : Fin k) (t : Fin k) : Vec k :=
  advCoef k t • e j + delta2 k t • u

/-- `DD` with list `j` replaced by the adversarial list. -/
def DavE {k : ℕ} [NeZero k] (j : Fin k) (i : Fin k) (t : Fin k) : Vec k :=
  if i = j then advPointE j t else DD i t

theorem small_coef {k : ℕ} (hk : 3 ≤ k) :
    0 < (1 / 50 : ℝ) / ((k : ℝ) - 2) ∧ (1 / 50 : ℝ) / ((k : ℝ) - 2) ≤ 1 / 50 := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨div_pos (by norm_num) (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem advCoef_of_ge {k : ℕ} {t : Fin k} (h0 : t.val ≠ 0) (h1 : t.val ≠ 1) :
    advCoef k t = 2 - (1 / 50) / ((k : ℝ) - 2) := by
  simp [advCoef, h0, h1]

theorem delta2_of_lt {k : ℕ} {t : Fin k} (h : t.val < 2) : delta2 k t = 0 := by
  simp [delta2, h]

theorem sum_advCoef {k : ℕ} (hk : 3 ≤ k) : (∑ t : Fin k, advCoef k t) = 2 * (k : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hn : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin n, advCoef (n + 2) i.succ.succ = 2 - (1 / 50) / (n : ℝ) := by
    intro i
    rw [advCoef_of_ge (by simp [Fin.val_succ]) (by simp [Fin.val_succ])]
    push_cast
    ring_nf
  simp only [hrest, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [advCoef, Fin.val_zero, Fin.val_succ, if_true]
  simp only [zero_add, one_ne_zero, if_false]
  push_cast
  field_simp
  ring

theorem sum_delta2 {k : ℕ} (hk : 3 ≤ k) : (∑ t : Fin k, delta2 k t) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hn1 : 1 ≤ n := by omega
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin n, delta2 (n + 2) i.succ.succ =
      ((i.val : ℝ) + 2 - ((n : ℝ) + 3) / 2) / (100 * ((n : ℝ) + 2)) := by
    intro i
    simp only [delta2, Fin.val_succ]
    rw [if_neg (by omega)]
    push_cast
    ring_nf
  rw [delta2_of_lt (by simp), delta2_of_lt (by simp), Finset.sum_congr rfl (fun i _ => hrest i)]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 2 - ((n : ℝ) + 3) / 2) /
    (100 * ((n : ℝ) + 2))) n]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_range_val_real n hn1]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (100 * ((n : ℝ) + 2)) ≠ 0 := by positivity
  field_simp
  ring

theorem abs_delta2_le {k : ℕ} [NeZero k] (t : Fin k) : |delta2 k t| ≤ 1 / 200 := by
  by_cases ht : t.val < 2
  · rw [delta2_of_lt ht]; norm_num
  · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    have hden : (0 : ℝ) < 100 * (k : ℝ) := by positivity
    rw [delta2, if_neg ht, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have ht1 : (1 : ℝ) ≤ t.val := by exact_mod_cast (by omega : 1 ≤ t.val)
    have htk : (t.val : ℝ) + 1 ≤ k := by exact_mod_cast t.isLt
    rw [abs_le]
    constructor <;> linarith

theorem advPointE_apply_self {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) (t : Fin k) :
    advPointE j t j = advCoef k t := by
  simp [advPointE, e, u, EuclideanSpace.single_apply, hj]

theorem advPointE_apply_zero {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) (t : Fin k) :
    advPointE j t (0 : Fin k) = delta2 k t := by
  simp [advPointE, e, u, EuclideanSpace.single_apply, Ne.symm hj]

theorem advCoef_pos {k : ℕ} (hk : 3 ≤ k) (t : Fin k) : 0 < advCoef k t := by
  have hs := small_coef hk
  unfold advCoef
  split_ifs <;> linarith

theorem advPointE_sub_sq {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) (t : Fin k) :
    ‖advPointE j t - centroid j‖ ^ 2 = (advCoef k t - 2) ^ 2 + delta2 k t ^ 2 := by
  rw [show advPointE j t - centroid j = (advCoef k t - 2) • e j + delta2 k t • e 0 by
    rw [advPointE, centroid_of_ne hj, u]; module]
  exact norm_axis_add_sq j 0 hj _ _

theorem advPointE_norm_sq {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) (t : Fin k) :
    ‖advPointE j t‖ ^ 2 = advCoef k t ^ 2 + delta2 k t ^ 2 :=
  norm_axis_add_sq j 0 hj _ _

theorem advPointE_of_lt {k : ℕ} [NeZero k] (j : Fin k) {t : Fin k} (ht : t.val < 2) :
    advPointE j t = advCoef k t • e j := by
  rw [advPointE, delta2_of_lt ht, zero_smul, add_zero]

theorem advPointE_ball_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    {t : Fin k} (h0 : t.val ≠ 0) (h1 : t.val ≠ 1) : ‖advPointE j t - centroid j‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [advPointE_sub_sq hj, advCoef_of_ge h0 h1]
  have hs := small_coef hk
  have hd := abs_delta2_le t
  have hd2 : delta2 k t ^ 2 ≤ (1 / 200) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  nlinarith

theorem advPointE_ball {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) (t : Fin k) :
    ‖advPointE j t - centroid j‖ ≤ 101 / 100 := by
  by_cases h0 : t.val = 0
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 101 / 100)).mp
    rw [advPointE_sub_sq hj, delta2_of_lt (by omega)]
    simp [advCoef, h0]; norm_num
  by_cases h1 : t.val = 1
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 101 / 100)).mp
    rw [advPointE_sub_sq hj, delta2_of_lt (by omega)]
    simp [advCoef, h1]; norm_num
  exact (advPointE_ball_one hk hj h0 h1).trans (by norm_num)

theorem advPointE_attained {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    ‖advPointE j ⟨1, by omega⟩ - centroid j‖ = 101 / 100 := by
  have h := advPointE_sub_sq hj (⟨1, by omega⟩ : Fin k)
  rw [delta2_of_lt (by simp)] at h
  simp only [advCoef] at h
  norm_num at h
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp (by rw [h]; norm_num)

theorem advPointE_voronoi {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (t : Fin k) : ∀ i, ‖advPointE j t - centroid j‖ ≤ ‖advPointE j t - centroid i‖ := by
  intro i
  by_cases hij : i = j
  · rw [hij]
  by_cases h0 : t.val = 0
  · rw [advPointE_of_lt j (by omega)]
    exact axis_voronoi_centroid hj hij (by simp [advCoef, h0]; norm_num)
  by_cases h1 : t.val = 1
  · rw [advPointE_of_lt j (by omega)]
    exact axis_voronoi_centroid hj hij (by simp [advCoef, h1]; norm_num)
  exact mem_voronoi_of_inscribed_ball (c := centroid) j 1
    (fun i hi => by simpa using centroid_sep hi) _ (advPointE_ball_one hk hj h0 h1) i

theorem advPointE_norm_zero {k : ℕ} [NeZero k] {j : Fin k} (hj : j ≠ 0) :
    ‖advPointE j 0‖ = 101 / 100 := by
  have h := advPointE_norm_sq hj (0 : Fin k)
  rw [delta2_of_lt (by simp)] at h
  simp only [advCoef] at h
  norm_num at h
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp (by rw [h]; norm_num)

theorem advCoef_delta2_injective {k : ℕ} (hk : 3 ≤ k) {t s : Fin k}
    (hc : advCoef k t = advCoef k s) (hd : delta2 k t = delta2 k s) : t = s := by
  have hsm := small_coef hk
  have hkpos : (0 : ℝ) < k := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  apply Fin.ext
  by_cases ht2 : t.val < 2
  · by_cases hs2 : s.val < 2
    · by_contra hne
      have : (t.val = 0 ∧ s.val = 1) ∨ (t.val = 1 ∧ s.val = 0) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [advCoef, h1, h2] at hc <;> norm_num at hc
    · rw [advCoef_of_ge (by omega) (by omega) (t := s)] at hc
      have : t.val = 0 ∨ t.val = 1 := by omega
      rcases this with h | h <;> simp [advCoef, h] at hc <;> linarith
  · by_cases hs2 : s.val < 2
    · rw [advCoef_of_ge (by omega) (by omega) (t := t)] at hc
      have : s.val = 0 ∨ s.val = 1 := by omega
      rcases this with h | h <;> simp [advCoef, h] at hc <;> linarith
    · simp only [delta2, if_neg ht2, if_neg hs2] at hd
      have hden : (100 * (k : ℝ)) ≠ 0 := by positivity
      field_simp at hd
      exact_mod_cast (by linarith : (t.val : ℝ) = s.val)

theorem advPointE_injective {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    Function.Injective (advPointE (k := k) j) := by
  intro t s h
  apply advCoef_delta2_injective hk
  · have := congrArg (fun v : Vec k => v j) h
    simpa [advPointE_apply_self hj] using this
  · have := congrArg (fun v : Vec k => v (0 : Fin k)) h
    simpa [advPointE_apply_zero hj] using this

theorem DavE_self {k : ℕ} [NeZero k] (j : Fin k) (t : Fin k) :
    DavE j j t = advPointE j t := by simp [DavE]

theorem DavE_of_ne {k : ℕ} [NeZero k] {j i : Fin k} (hij : i ≠ j) (t : Fin k) :
    DavE j i t = DD i t := by simp [DavE, hij]

/-- Every list of `DD` other than `j` has `j`-th coordinate `0`. -/
theorem DD_apply_other {k : ℕ} [NeZero k] {j i : Fin k} (hj : j ≠ 0) (hij : i ≠ j)
    (t : Fin k) : DD i t j = 0 := by
  by_cases hi0 : i = 0
  · rw [hi0, DD_zero]
    simp [list0Point, u, e, EuclideanSpace.single_apply, hj]
  · rw [DD_of_ne hi0, listJD_apply_other hi0 hj (Ne.symm hij) t]

theorem DavE_injective {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    Function.Injective (fun p : Fin k × Fin k => DavE j p.1 p.2) := by
  rintro ⟨i, t⟩ ⟨l, s⟩ h
  have hcoord : DavE j i t j = DavE j l s j := congrArg (fun v : Vec k => v j) h
  by_cases hij : i = j
  · by_cases hlj : l = j
    · subst hij hlj
      have : t = s := advPointE_injective hk hj (by simpa [DavE] using h)
      rw [this]
    · rw [hij, DavE_self, advPointE_apply_self hj, DavE_of_ne hlj, DD_apply_other hj hlj] at hcoord
      exact absurd hcoord (advCoef_pos hk t).ne'
  · by_cases hlj : l = j
    · rw [hlj, DavE_self, advPointE_apply_self hj, DavE_of_ne hij, DD_apply_other hj hij] at hcoord
      exact absurd hcoord.symm (advCoef_pos hk s).ne'
    · have h' : DD i t = DD l s := by simpa [DavE, hij, hlj] using h
      exact DD_injective hk h'

/-- `DD` attains its radii: slot `0` of each list is at distance exactly `ρ_i`. -/
theorem DD_radius_exact {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    BallRadiusExact (DD (k := k)) (centroid (k := k)) (rhoD (k := k)) := by
  refine ⟨DD_ball hk, fun i => ⟨0, ?_⟩⟩
  by_cases hi : i = 0
  · subst hi
    rw [DD_zero, centroid_zero, sub_zero, norm_list0Point_eq, list0Coeff_zero, abs_neg,
      abs_of_nonneg (rho0_nonneg k)]
    simp [rhoD]
  · rw [DD_of_ne hi, listJD_zero, centroid_of_ne hi,
      show ((301 / 100 : ℝ) • e i) - (2 : ℝ) • e i = (101 / 100 : ℝ) • e i by module,
      norm_smul]
    have he : ‖e (k := k) i‖ = 1 := by simp [e]
    rw [he, mul_one, Real.norm_eq_abs]
    simp [rhoD, hi]
    norm_num

theorem DD_exact_metadata {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    DistinctExactVoronoiMetadataConsistent (DD (k := k)) (centroid (k := k))
      (rhoD (k := k)) :=
  ⟨DD_injective hk, DD_radius_exact hk, DD_mean hk, DD_voronoi hk⟩

theorem DavE_exact_metadata {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0) :
    DistinctExactVoronoiMetadataConsistent (DavE j) (centroid (k := k)) (rhoD (k := k)) := by
  refine ⟨DavE_injective hk hj, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i t
    by_cases hij : i = j
    · rw [hij, DavE_self]
      simpa [rhoD, hj] using advPointE_ball hk hj t
    · rw [DavE_of_ne hij t]
      exact DD_ball hk i t
  · intro i
    by_cases hij : i = j
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [hij, DavE_self, advPointE_attained hk hj]
      simp [rhoD, hj]
    · obtain ⟨t, ht⟩ := (DD_radius_exact hk).2 i
      exact ⟨t, by rw [DavE_of_ne hij t]; exact ht⟩
  · intro i
    by_cases hij : i = j
    · rw [hij]
      simp only [DavE_self]
      rw [show (∑ t, advPointE j t) =
          (∑ t, advCoef k t) • e j + (∑ t, delta2 k t) • u by
        simp only [advPointE, Finset.sum_add_distrib, Finset.sum_smul]]
      rw [sum_advCoef hk, sum_delta2 hk, zero_smul, add_zero, centroid_of_ne hj]
      module
    · simp only [DavE_of_ne hij]
      exact DD_mean hk i
  · intro i t i'
    by_cases hij : i = j
    · rw [hij, DavE_self]
      exact advPointE_voronoi hk hj t i'
    · rw [DavE_of_ne hij t]
      exact DD_voronoi hk i t i'

/-- Every opened point of `DavE j` (lists other than `j`) has norm above `1.01`. -/
theorem DavE_other_norm_gt {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j i : Fin k} (hij : i ≠ j)
    (t : Fin k) : 101 / 100 < ‖(0 : Vec k) - DavE j i t‖ := by
  rw [DavE_of_ne hij t, zero_sub, norm_neg]
  by_cases hi0 : i = 0
  · subst i
    rw [DD_zero]
    exact list0_norm_gt hk t
  · rw [DD_of_ne hi0]
    exact listJD_norm_gt hk hi0 t

theorem DavE_not_prefixExact {k : ℕ} [NeZero k] (hk : 3 ≤ k) {j : Fin k} (hj : j ≠ 0)
    (S : Finset (Fin k)) (hjS : j ∉ S) :
    ¬ PrefixExact (q := (0 : Vec k)) (DavE j) S := by
  rintro ⟨i, hiS, t, hmin⟩
  have hij : i ≠ j := fun h => hjS (h ▸ hiS)
  have hle := hmin j 0
  have hgt := DavE_other_norm_gt hk hij t
  rw [DavE_self] at hle
  simp only [zero_sub, norm_neg] at hle hgt
  rw [advPointE_norm_zero hj] at hle
  linarith

/-- The strongest metadata class on the price-of-certainty instance. -/
abbrev StrongClass (k : ℕ) [NeZero k] : (Fin k → Fin k → Vec k) → Prop :=
  fun D => DistinctExactVoronoiMetadataConsistent D (centroid (k := k)) (rhoD (k := k))

/-- **Price of certainty, exact radii.**  For every `k ≥ 3`, the database `DD` of `k²`
pairwise distinct points in `ℝ^k` (`k` lists of `k` points) has exact means `centroid`,
exact (attained) radii `rhoD` and every point in its own Voronoi cell.  List `0` alone
contains the nearest neighbour of `q = 0`.  Yet every exact rule on any metadata class
`P` containing this strongest class (so a rule told the exact means, the exact radii,
Voronoi membership and distinctness, or anything less) opens all `k` lists on `DD`.
Work is counted as `k` centroid scores plus `k` points per opened list, so the
ratio is `(k + 1) / 2`. -/
theorem price_of_certainty_exact {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (P : (Fin k → Fin k → Vec k) → Prop) (hP : ∀ D, StrongClass k D → P D) :
    StrongClass k DD ∧
      PrefixExact (q := (0 : Vec k)) DD ({0} : Finset (Fin k)) ∧
      (∀ (R : RuleOn (m := k) (0 : Vec k) P) (S : Finset (Fin k)),
        R.stop DD S → S = Finset.univ) ∧
      (openedWork k (Finset.univ : Finset (Fin k)) : ℝ) /
          (openedWork k ({0} : Finset (Fin k)) : ℝ) = ((k : ℝ) + 1) / 2 := by
  refine ⟨DD_exact_metadata hk, DD_oracle_exact hk, ?_, price_of_certainty_work_ratio hk⟩
  intro R S hstop
  by_contra hS
  obtain ⟨j, hjS⟩ : ∃ j, j ∉ S := by
    by_contra h
    push_neg at h
    exact hS (Finset.eq_univ_of_forall h)
  have hDD := hP _ (DD_exact_metadata hk)
  by_cases hj0 : j = 0
  · exact not_prefixExact_DD_of_zero_not_mem hk S (hj0 ▸ hjS) (R.exactness DD S hDD hstop)
  · have hDav := hP _ (DavE_exact_metadata hk hj0)
    have hstop' : R.stop (DavE j) S := R.agree DD (DavE j) S hDD hDav hstop (by
      intro i hiS t
      have hij : i ≠ j := fun h => hjS (h ▸ hiS)
      rw [DavE_of_ne hij])
    exact DavE_not_prefixExact hk hj0 S hjS (R.exactness (DavE j) S hDav hstop')

/-- The exact-radius theorem covers every rule structure of `IndexRecall.Stopping`
(radius bounds, with or without Voronoi membership and distinctness) and the
exact-radius classes: each must open all lists on `DD`. -/
theorem price_of_certainty_exact_all_classes {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    (∀ (R : MetadataRule (m := k) (0 : Vec k) centroid rhoD) S, R.stop DD S →
        S = Finset.univ) ∧
      (∀ (R : VoronoiMetadataRule (m := k) (0 : Vec k) centroid rhoD) S, R.stop DD S →
        S = Finset.univ) ∧
      (∀ (R : DistinctVoronoiMetadataRule (m := k) (0 : Vec k) centroid rhoD) S,
        R.stop DD S → S = Finset.univ) ∧
      (∀ (R : RuleOn (m := k) (0 : Vec k)
          (fun D => ExactMetadataConsistent D centroid rhoD)) S,
        R.stop DD S → S = Finset.univ) ∧
      (∀ (R : RuleOn (m := k) (0 : Vec k)
          (fun D => ExactVoronoiMetadataConsistent D centroid rhoD)) S,
        R.stop DD S → S = Finset.univ) := by
  refine ⟨fun R => (price_of_certainty_exact hk _ ?_).2.2.1 R.toRuleOn,
    fun R => (price_of_certainty_exact hk _ ?_).2.2.1 R.toRuleOn,
    fun R => (price_of_certainty_exact hk _ ?_).2.2.1 R.toRuleOn,
    (price_of_certainty_exact hk _ ?_).2.2.1, (price_of_certainty_exact hk _ ?_).2.2.1⟩
  all_goals intro D hD
  · exact hD.weaken.2.2.2.2
  · exact hD.weaken.2.2.2.1
  · exact hD.weaken.2.2.1
  · exact hD.weaken.2.1
  · exact hD.weaken.1

/-! ## Top-`n` version -/

/-- The opened lists contain a true top-`n`: every unopened point has at least `n`
opened points at least as close to `q`. -/
def PrefixExactTop {d k m : ℕ} (q : Vec d) (D : Fin k → Fin m → Vec d) (S : Finset (Fin k))
    (n : ℕ) : Prop :=
  ∀ j ∉ S, ∀ t, n ≤ (Finset.univ.filter
    (fun p : Fin k × Fin m => p.1 ∈ S ∧ ‖q - D p.1 p.2‖ ≤ ‖q - D j t‖)).card

/-- A stopping rule on the class `P` that must return a true top-`n`. -/
structure RuleOnTop {d k m : ℕ} (q : Vec d) (P : (Fin k → Fin m → Vec d) → Prop) (n : ℕ) where
  stop : (Fin k → Fin m → Vec d) → Finset (Fin k) → Prop
  agree : ∀ D D' S, P D → P D' → stop D S → AgreeOnOpened D D' S → stop D' S
  exactness : ∀ D S, P D → stop D S → PrefixExactTop q D S n

theorem list0_norm_lt_six_fifths {k : ℕ} [NeZero k] {t : Fin k} (ht : t ≠ 0) :
    ‖list0Point k t‖ < 6 / 5 := by
  rw [norm_list0Point_eq, list0Coeff_of_ne ht, abs_of_pos (rho0_term_pos k t)]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have htk : (t.val : ℝ) < k := by exact_mod_cast t.isLt
  have hden : (((100 * k : ℕ) : ℝ)) = 100 * (k : ℝ) := by push_cast; ring
  rw [hden]
  have : (t.val : ℝ) / (100 * (k : ℝ)) < 1 / 100 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- No opened point is as close as `target`, so the count is `0`. -/
theorem filter_card_eq_zero {d k m : ℕ} (q : Vec d) (D : Fin k → Fin m → Vec d)
    (S : Finset (Fin k)) (r : ℝ) (h : ∀ i ∈ S, ∀ t, r < ‖q - D i t‖) :
    (Finset.univ.filter
      (fun p : Fin k × Fin m => p.1 ∈ S ∧ ‖q - D p.1 p.2‖ ≤ r)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨i, t⟩ _ ⟨hi, hle⟩
  exact absurd hle (not_le.mpr (h i hi t))

/-- **Price of certainty, top-`n`.**  For `1 ≤ n ≤ k - 1` the same instance works:
list `0` contains a true top-`n` of `q = 0` in `DD`, yet every rule that must return
a true top-`n` on any class containing the strongest class opens all `k` lists. -/
theorem price_of_certainty_exact_top {k : ℕ} [NeZero k] (hk : 3 ≤ k) (n : ℕ)
    (hn1 : 1 ≤ n) (hnk : n ≤ k - 1)
    (P : (Fin k → Fin k → Vec k) → Prop) (hP : ∀ D, StrongClass k D → P D) :
    StrongClass k DD ∧
      PrefixExactTop (0 : Vec k) DD ({0} : Finset (Fin k)) n ∧
      (∀ (R : RuleOnTop (m := k) (0 : Vec k) P n) (S : Finset (Fin k)),
        R.stop DD S → S = Finset.univ) := by
  classical
  refine ⟨DD_exact_metadata hk, ?_, ?_⟩
  · intro j hj t
    have hj0 : j ≠ 0 := by simpa using hj
    have hfar : (6 / 5 : ℝ) < ‖(0 : Vec k) - DD j t‖ := by
      rw [zero_sub, norm_neg, DD_of_ne hj0]
      exact listJD_norm_gt_six_fifths hk hj0 t
    have hsub : ((Finset.univ.erase (0 : Fin k)).image (fun s => ((0 : Fin k), s))) ⊆
        Finset.univ.filter (fun p : Fin k × Fin k => p.1 ∈ ({0} : Finset (Fin k)) ∧
          ‖(0 : Vec k) - DD p.1 p.2‖ ≤ ‖(0 : Vec k) - DD j t‖) := by
      intro p hp
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      simp only [zero_sub, norm_neg] at hfar ⊢
      rw [DD_zero]
      linarith [list0_norm_lt_six_fifths hs0]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · intro R S hstop
    by_contra hS
    obtain ⟨j, hjS⟩ : ∃ j, j ∉ S := by
      by_contra h
      push_neg at h
      exact hS (Finset.eq_univ_of_forall h)
    have hDD := hP _ (DD_exact_metadata hk)
    by_cases hj0 : j = 0
    · subst hj0
      have hex := R.exactness DD S hDD hstop 0 hjS ⟨1, by omega⟩
      rw [filter_card_eq_zero _ _ S _ (fun i hi t => by
        have hi0 : i ≠ 0 := fun h => hjS (h ▸ hi)
        rw [zero_sub, norm_neg, zero_sub, norm_neg, DD_zero, DD_of_ne hi0]
        exact (list0_z1_norm_lt_six_fifths hk).trans (listJD_norm_gt_six_fifths hk hi0 t))]
        at hex
      omega
    · have hDav := hP _ (DavE_exact_metadata hk hj0)
      have hstop' : R.stop (DavE j) S := R.agree DD (DavE j) S hDD hDav hstop (by
        intro i hiS t
        have hij : i ≠ j := fun h => hjS (h ▸ hiS)
        rw [DavE_of_ne hij])
      have hex := R.exactness (DavE j) S hDav hstop' j hjS 0
      rw [filter_card_eq_zero _ _ S _ (fun i hi t => by
        have hij : i ≠ j := fun h => hjS (h ▸ hi)
        rw [DavE_self, zero_sub, norm_neg, advPointE_norm_zero hj0]
        exact DavE_other_norm_gt hk hij t)] at hex
      omega

/-! ## Spherical cap: both cases and attainment -/

/-- **Cap bound, both cases.**  For unit `q`, `c`, `x` with `⟪x, c⟫ ≥ cos θ`: if
`⟪q, c⟫ ≤ cos θ` (the query is outside the cap) then
`⟪q, x⟫ ≤ ⟪q, c⟫ cos θ + √(1 - ⟪q, c⟫²) √(1 - cos² θ)`, and otherwise the bound is `1`.
`spherical_cap_inner_bound` is the first case; without the angle hypothesis the
formula is false (at `q = c` the point `x = q` scores `1`). -/
theorem spherical_cap_inner_bound_cases {d : ℕ} (q c x : Vec d) (cθ : ℝ)
    (hq : ‖q‖ = 1) (hc : ‖c‖ = 1) (hx : ‖x‖ = 1) (hcap : cθ ≤ ⟪x, c⟫_ℝ) :
    ⟪q, x⟫_ℝ ≤ if ⟪q, c⟫_ℝ ≤ cθ then
      ⟪q, c⟫_ℝ * cθ + Real.sqrt (1 - ⟪q, c⟫_ℝ ^ 2) * Real.sqrt (1 - cθ ^ 2) else 1 := by
  split_ifs with h
  · exact spherical_cap_inner_bound q c x cθ hq hc hx hcap h
  · have := real_inner_le_norm q x
    rw [hq, hx, one_mul] at this
    exact this

/-- **The cap bound is attained.**  For unit `q`, `c` with `q` not parallel to `c` and
`-1 ≤ cos θ ≤ 1`, the point `x = cos θ c + sin θ w` (with `w` the unit direction of
`q - ⟪q, c⟫ c`) is a unit vector on the cap boundary whose score equals the bound. -/
theorem spherical_cap_bound_attained {d : ℕ} (q c : Vec d) (cθ : ℝ)
    (hq : ‖q‖ = 1) (hc : ‖c‖ = 1) (hcθ1 : -1 ≤ cθ) (hcθ2 : cθ ≤ 1)
    (hperp : q - ⟪q, c⟫_ℝ • c ≠ 0) :
    ∃ x : Vec d, ‖x‖ = 1 ∧ ⟪x, c⟫_ℝ = cθ ∧
      ⟪q, x⟫_ℝ = ⟪q, c⟫_ℝ * cθ + Real.sqrt (1 - ⟪q, c⟫_ℝ ^ 2) * Real.sqrt (1 - cθ ^ 2) := by
  set a : ℝ := ⟪q, c⟫_ℝ
  set qp : Vec d := q - a • c
  set r : ℝ := ‖qp‖
  set sθ : ℝ := Real.sqrt (1 - cθ ^ 2)
  have hcc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have hqp_c : ⟪qp, c⟫_ℝ = 0 := by
    simp only [qp, inner_sub_left, real_inner_smul_left, hcc, a]; ring
  have hr_sq : r ^ 2 = 1 - a ^ 2 := by
    simp only [r, qp]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hq, hc]
    simp only [a]; ring
  have hr_pos : 0 < r := norm_pos_iff.mpr hperp
  have hr_eq : r = Real.sqrt (1 - a ^ 2) := by
    rw [← hr_sq, Real.sqrt_sq hr_pos.le]
  have hsθ_sq : sθ ^ 2 = 1 - cθ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq_qp : ⟪q, qp⟫_ℝ = r ^ 2 := by
    have : q = qp + a • c := by simp only [qp]; abel
    conv_lhs => rw [this]
    have hc_qp : ⟪c, qp⟫_ℝ = 0 := by rw [real_inner_comm]; exact hqp_c
    rw [inner_add_left, real_inner_smul_left, hc_qp, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  set w : Vec d := r⁻¹ • qp
  have hw_c : ⟪w, c⟫_ℝ = 0 := by simp only [w, real_inner_smul_left, hqp_c, mul_zero]
  have hc_w : ⟪c, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_c
  have hww : ⟪w, w⟫_ℝ = 1 := by
    simp only [w]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    rfl
  have hq_w : ⟪q, w⟫_ℝ = r := by
    simp only [w, real_inner_smul_right, hq_qp]
    field_simp
  refine ⟨cθ • c + sθ • w, ?_, ?_, ?_⟩
  · have hsq : ‖cθ • c + sθ • w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hcc, hww, hw_c, hc_w]
      nlinarith
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [hsq]; norm_num)
  · simp only [inner_add_left, real_inner_smul_left, hcc, hw_c]; ring
  · simp only [inner_add_right, real_inner_smul_right, hq_w, hr_eq]
    simp only [a]; ring

/-- A single bisector bound is attained by a point on the bisector of `c_i` and
`c_j`, so it is sharp as a half-space bound.  (The maximum over `i` of these bounds
is only a relaxation of the Voronoi cell `V_j`.) -/
theorem voronoi_bisector_attained {d : ℕ} (q ci cj : Vec d) (hne : ci ≠ cj)
    (hpos : 0 ≤ ‖q - cj‖ ^ 2 - ‖q - ci‖ ^ 2) :
    ∃ x : Vec d, ‖x - cj‖ = ‖x - ci‖ ∧
      ‖q - cj‖ ^ 2 - ‖q - ci‖ ^ 2 = 2 * ‖cj - ci‖ * ‖q - x‖ := by
  set A := ‖q - cj‖ ^ 2 - ‖q - ci‖ ^ 2
  set n := ‖cj - ci‖
  have hn : 0 < n := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  set s : ℝ := A / (2 * n ^ 2)
  have hs : 0 ≤ s := div_nonneg hpos (by positivity)
  refine ⟨q + s • (cj - ci), ?_, ?_⟩
  · have hid := voronoi_identity q ci cj (q + s • (cj - ci))
    have hin : ⟪q + s • (cj - ci) - q, ci - cj⟫_ℝ = -s * n ^ 2 := by
      rw [show q + s • (cj - ci) - q = (-s) • (ci - cj) by module, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_sub_rev ci cj]
    rw [hin] at hid
    have hz : ‖q + s • (cj - ci) - cj‖ ^ 2 - ‖q + s • (cj - ci) - ci‖ ^ 2 = 0 := by
      rw [hid]; simp only [s]; field_simp; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)
  · rw [show q - (q + s • (cj - ci)) = (-s) • (cj - ci) by module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg hs]
    simp only [s]
    field_simp
    ring

end IndexRecall.Stopping
