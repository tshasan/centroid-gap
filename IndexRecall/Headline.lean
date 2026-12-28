import IndexRecall
import Lloyd

/-! # Headline statements

Each theorem the paper cites, restated so a reader can check what is proved without
reading the development.  Every proof here is a one-line link to the theorem in the
library (`:= IndexRecall.…`), so the statement below is exactly what Lean checked.

The stopping theorems (Section `Stopping`) are written out in plain Mathlib terms:
a database is `D : Fin k → Fin m → EuclideanSpace ℝ (Fin d)` (list `i`, slot `t`), a
stopping rule is any predicate `stop D S` ("stop after opening the lists `S`"), and the
metadata class is spelled out as hypotheses on `D`.  The other sections restate the
library theorems with the library's own definitions, which are documented in the
files named in each docstring.
-/

noncomputable section
open scoped InnerProductSpace

namespace Headline

open IndexRecall.Stopping

/-! ## Stopping -/

/-- A rule `stop` whose decision depends only on the opened lists, among databases
satisfying `P`, and that is exact on every database satisfying `P`. -/
def IsExactRule {d k m : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (P : (Fin k → Fin m → EuclideanSpace ℝ (Fin d)) → Prop)
    (stop : (Fin k → Fin m → EuclideanSpace ℝ (Fin d)) → Finset (Fin k) → Prop) : Prop :=
  (∀ D D' S, P D → P D' → stop D S → (∀ i ∈ S, ∀ t, D i t = D' i t) → stop D' S) ∧
    (∀ D S, P D → stop D S → ∃ i ∈ S, ∃ t, ∀ j s, ‖q - D i t‖ ≤ ‖q - D j s‖)

theorem IsExactRule.toRuleOn {d k m : ℕ} {q : EuclideanSpace ℝ (Fin d)}
    {P : (Fin k → Fin m → EuclideanSpace ℝ (Fin d)) → Prop}
    {stop : (Fin k → Fin m → EuclideanSpace ℝ (Fin d)) → Finset (Fin k) → Prop}
    (h : IsExactRule q P stop) : ∃ R : RuleOn (m := m) q P, R.stop = stop :=
  ⟨⟨stop, h.1, h.2⟩, rfl⟩

/-- **Ball soundness (top-1).**  If every list lies in `B(c_j, ρ_j)`, `y` is at least as
close to `q` as every point of the opened lists `S`, and `‖q - y‖ ≤ ‖q - c_j‖ - ρ_j` for
every unopened `j`, then `y` is at least as close as every point. -/
theorem ball_soundness {d k m : ℕ} (D : Fin k → Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (ρ : Fin k → ℝ) (q y : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin k)) (hball : ∀ j t, ‖D j t - c j‖ ≤ ρ j)
    (hbest : ∀ j ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D j t‖)
    (hsep : ∀ j ∉ S, ‖q - y‖ ≤ ‖q - c j‖ - ρ j) :
    ∀ j t, ‖q - y‖ ≤ ‖q - D j t‖ :=
  IndexRecall.Stopping.safe_stop_exact_top1 D c ρ q y S hball hbest hsep

/-- **Spherical cap bound, both cases.**  For unit `q, c, x` with `⟪x, c⟫ ≥ cos θ`:
`⟪q, x⟫ ≤ ⟪q,c⟫ cos θ + √(1-⟪q,c⟫²) √(1-cos²θ)` when `⟪q, c⟫ ≤ cos θ`, and `≤ 1`
otherwise.  (The formula alone is false when `⟪q, c⟫ > cos θ`.) -/
theorem spherical_cap_bound {d : ℕ} (q c x : EuclideanSpace ℝ (Fin d)) (cθ : ℝ)
    (hq : ‖q‖ = 1) (hc : ‖c‖ = 1) (hx : ‖x‖ = 1) (hcap : cθ ≤ ⟪x, c⟫_ℝ) :
    ⟪q, x⟫_ℝ ≤ if ⟪q, c⟫_ℝ ≤ cθ then
      ⟪q, c⟫_ℝ * cθ + Real.sqrt (1 - ⟪q, c⟫_ℝ ^ 2) * Real.sqrt (1 - cθ ^ 2) else 1 :=
  IndexRecall.Stopping.spherical_cap_inner_bound_cases q c x cθ hq hc hx hcap

/-- **The cap bound is attained** when `q` is not parallel to `c`. -/
theorem spherical_cap_bound_sharp {d : ℕ} (q c : EuclideanSpace ℝ (Fin d)) (cθ : ℝ)
    (hq : ‖q‖ = 1) (hc : ‖c‖ = 1) (hcθ1 : -1 ≤ cθ) (hcθ2 : cθ ≤ 1)
    (hperp : q - ⟪q, c⟫_ℝ • c ≠ 0) :
    ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 ∧ ⟪x, c⟫_ℝ = cθ ∧
      ⟪q, x⟫_ℝ = ⟪q, c⟫_ℝ * cθ + Real.sqrt (1 - ⟪q, c⟫_ℝ ^ 2) * Real.sqrt (1 - cθ ^ 2) :=
  IndexRecall.Stopping.spherical_cap_bound_attained q c cθ hq hc hcθ1 hcθ2 hperp

/-- **Voronoi bisector bound.**  If `x` is at least as close to `c_j` as to `c_i`, then
`‖q - c_j‖² - ‖q - c_i‖² ≤ 2 ‖c_j - c_i‖ ‖q - x‖`. -/
theorem bisector_bound {d : ℕ} (q ci cj x : EuclideanSpace ℝ (Fin d))
    (h : ‖x - cj‖ ≤ ‖x - ci‖) :
    ‖q - cj‖ ^ 2 - ‖q - ci‖ ^ 2 ≤ 2 * ‖cj - ci‖ * ‖q - x‖ :=
  IndexRecall.Stopping.voronoi_bisector_lower_bound q ci cj x h

/-- **Instance optimality of the ball rule, exact radii, lists of size `m ≥ 4`.**  Let
`stop` be any exact rule for databases whose lists have mean `c_j` and bounding radius
exactly `ρ_j`.  If it stops at `S` on such a `D`, and `y` is at least as close to `q` as
every opened point, then no point `x` of an unopened ball `B(c_j, ρ_j)` is strictly
closer to `q` than `y`. -/
theorem ball_rule_instance_optimal {d k m : ℕ} (hm : 4 ≤ m) (q : EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (ρ : Fin k → ℝ)
    (stop : (Fin k → Fin m → EuclideanSpace ℝ (Fin d)) → Finset (Fin k) → Prop)
    (hrule : IsExactRule q (fun D => ((∀ j t, ‖D j t - c j‖ ≤ ρ j) ∧
      ∀ j, ∃ t, ‖D j t - c j‖ = ρ j) ∧ ∀ j, ∑ t, D j t = (m : ℝ) • c j) stop)
    (D : Fin k → Fin m → EuclideanSpace ℝ (Fin d))
    (hball : ∀ j t, ‖D j t - c j‖ ≤ ρ j) (hattained : ∀ j, ∃ t, ‖D j t - c j‖ = ρ j)
    (hmean : ∀ j, ∑ t, D j t = (m : ℝ) • c j)
    (S : Finset (Fin k)) (hstop : stop D S) (j : Fin k) (hj : j ∉ S)
    (y x : EuclideanSpace ℝ (Fin d)) (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hx : ‖x - c j‖ ≤ ρ j) : ‖q - y‖ ≤ ‖q - x‖ := by
  obtain ⟨R, rfl⟩ := hrule.toRuleOn
  by_contra hlt
  exact IndexRecall.Stopping.safe_prefix_stop_instance_optimal_exact q c ρ R D S j y x hstop hj
    ⟨⟨hball, hattained⟩, hmean⟩ hm hbest hx (lt_of_not_ge hlt)

/-- **Instance optimality with Voronoi membership, exact radii, `m ≥ 4`.**  As above for
a rule that also knows every point is in its own Voronoi cell, when the other centres
are at least `2 r` from `c_j` and `2 ρ_j ≤ (m - 2) r`: no point of `V_j ∩ B(c_j, ρ_j)` is
strictly closer to `q` than `y`. -/
theorem voronoi_rule_instance_optimal {d k m : ℕ} (hm : 4 ≤ m)
    (q : EuclideanSpace ℝ (Fin d)) (c : Fin k → EuclideanSpace ℝ (Fin d)) (ρ : Fin k → ℝ)
    (stop : (Fin k → Fin m → EuclideanSpace ℝ (Fin d)) → Finset (Fin k) → Prop)
    (hrule : IsExactRule q (fun D => ((∀ j t, ‖D j t - c j‖ ≤ ρ j) ∧
      ∀ j, ∃ t, ‖D j t - c j‖ = ρ j) ∧ (∀ j, ∑ t, D j t = (m : ℝ) • c j) ∧
      ∀ j t i, ‖D j t - c j‖ ≤ ‖D j t - c i‖) stop)
    (D : Fin k → Fin m → EuclideanSpace ℝ (Fin d))
    (hball : ∀ j t, ‖D j t - c j‖ ≤ ρ j) (hattained : ∀ j, ∃ t, ‖D j t - c j‖ = ρ j)
    (hmean : ∀ j, ∑ t, D j t = (m : ℝ) • c j)
    (hvor : ∀ j t i, ‖D j t - c j‖ ≤ ‖D j t - c i‖)
    (S : Finset (Fin k)) (hstop : stop D S) (j : Fin k) (hj : j ∉ S) (r : ℝ)
    (hsep : ∀ i ≠ j, 2 * r ≤ ‖c i - c j‖) (hρr : 2 * ρ j ≤ ((m : ℝ) - 2) * r)
    (y x : EuclideanSpace ℝ (Fin d)) (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖)
    (hx : ‖x - c j‖ ≤ ρ j) (hxV : ∀ i, ‖x - c j‖ ≤ ‖x - c i‖) : ‖q - y‖ ≤ ‖q - x‖ := by
  obtain ⟨R, rfl⟩ := hrule.toRuleOn
  by_contra hlt
  exact IndexRecall.Stopping.voronoi_safe_prefix_stop_instance_optimal_exact q c ρ R D S j y x
    r hstop hj ⟨⟨hball, hattained⟩, hmean, hvor⟩ hsep hm hρr hbest hx hxV (lt_of_not_ge hlt)

/-- **Price of certainty.**  For every `k ≥ 3` there is a database `D` of `k²` pairwise
distinct points in `ℝ^k` (`k` lists of `k` points), with centres `c` and radii `ρ`,
such that: every list has mean `c_i`, bounding radius exactly `ρ_i` (attained), and
every point lies in its own Voronoi cell; list `0` contains a nearest neighbour of
`q = 0`; yet every exact rule for the class of such databases (same `c`, `ρ`, distinct
points, Voronoi membership) opens all `k` lists on `D`. -/
theorem price_of_certainty (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    ∃ (D : Fin k → Fin k → EuclideanSpace ℝ (Fin k)) (c : Fin k → EuclideanSpace ℝ (Fin k))
      (ρ : Fin k → ℝ),
      Function.Injective (fun p : Fin k × Fin k => D p.1 p.2) ∧
      (∀ i t, ‖D i t - c i‖ ≤ ρ i) ∧ (∀ i, ∃ t, ‖D i t - c i‖ = ρ i) ∧
      (∀ i, ∑ t, D i t = (k : ℝ) • c i) ∧ (∀ i t i', ‖D i t - c i‖ ≤ ‖D i t - c i'‖) ∧
      (∃ t, ∀ i s, ‖0 - D 0 t‖ ≤ ‖0 - D i s‖) ∧
      ∀ stop : (Fin k → Fin k → EuclideanSpace ℝ (Fin k)) → Finset (Fin k) → Prop,
        IsExactRule 0 (fun D' => Function.Injective (fun p : Fin k × Fin k => D' p.1 p.2) ∧
          ((∀ i t, ‖D' i t - c i‖ ≤ ρ i) ∧ (∀ i, ∃ t, ‖D' i t - c i‖ = ρ i)) ∧
          (∀ i, ∑ t, D' i t = (k : ℝ) • c i) ∧ (∀ i t i', ‖D' i t - c i‖ ≤ ‖D' i t - c i'‖))
          stop →
        ∀ S, stop D S → S = Finset.univ := by
  obtain ⟨hD, ⟨i, hi, t, ht⟩, hall, -⟩ :=
    IndexRecall.Stopping.price_of_certainty_exact hk _ (fun _ h => h)
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  refine ⟨DD, centroid, rhoD, hD.1, hD.2.1.1, hD.2.1.2, hD.2.2.1, hD.2.2.2, ⟨t, ht⟩, ?_⟩
  intro stop hrule
  obtain ⟨R, rfl⟩ := hrule.toRuleOn
  exact hall R

/-- **Price of certainty, top-`n`** (`1 ≤ n ≤ k - 1`), on the same database `DD`, with
`PrefixExactTop q D S n`: every unopened point has at least `n` opened points at least
as close to `q`. -/
theorem price_of_certainty_top (k : ℕ) [NeZero k] (hk : 3 ≤ k) (n : ℕ) (hn1 : 1 ≤ n)
    (hnk : n ≤ k - 1) :
    PrefixExactTop (0 : EuclideanSpace ℝ (Fin k)) DD ({0} : Finset (Fin k)) n ∧
      ∀ (R : RuleOnTop (m := k) (0 : EuclideanSpace ℝ (Fin k)) (StrongClass k) n) S,
        R.stop DD S → S = Finset.univ :=
  (IndexRecall.Stopping.price_of_certainty_exact_top hk n hn1 hnk _ (fun _ h => h)).2

open Classical in
/-- **Randomized price of certainty** (`StoppingRandomized.lean`).  A randomized,
possibly adaptive rule is a finite family of deterministic runs `run i` (the set of
lists opened on each database; on two databases of the strongest class `StrongClass k`
that agree on the opened lists, a run opens the same lists) with weights `w i ≥ 0`
summing to `1`.  If it returns a true top-`n` with probability `≥ 1 - δ` on each of the
`k` twins `twin j` (all in `StrongClass k`, where `twin 0 = DD`), then on `DD`, where list
`0` alone holds a true top-`n`, it opens at least `k (1 - δ)` lists in expectation and
all `k` lists with probability at least `1 - k δ`. -/
theorem randomized_price_of_certainty (k : ℕ) [NeZero k] (hk : 3 ≤ k) (n : ℕ)
    (hn1 : 1 ≤ n) (hnk : n ≤ k - 1) {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (run : ι → (Fin k → Fin k → EuclideanSpace ℝ (Fin k)) → Finset (Fin k))
    (hagree : ∀ i D D', StrongClass k D → StrongClass k D' →
      (∀ j ∈ run i D, ∀ t, D j t = D' j t) → run i D' = run i D)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (δ : ℝ)
    (hsucc : ∀ j : Fin k,
      1 - δ ≤ ∑ i, if PrefixExactTop (0 : EuclideanSpace ℝ (Fin k)) (twin j) (run i (twin j)) n
        then w i else 0) :
    PrefixExactTop (0 : EuclideanSpace ℝ (Fin k)) DD ({0} : Finset (Fin k)) n ∧
      (∀ j : Fin k, StrongClass k (twin j)) ∧
      (k : ℝ) * (1 - δ) ≤ ∑ i, w i * (run i DD).card ∧
      1 - (k : ℝ) * δ ≤ ∑ i, if run i DD = Finset.univ then w i else 0 := by
  let A : ι → RunOn (m := k) (0 : EuclideanSpace ℝ (Fin k)) (StrongClass k) :=
    fun i => ⟨run i, hagree i⟩
  have h := IndexRecall.Stopping.randomized_price_of_certainty hk n hn1 hnk _ (fun _ h => h)
    w A hw0 hw1 δ (fun j => by convert hsucc j)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  convert h.2.2.2

/-- **Sharp Voronoi region (iff).**  See `voronoi_region_characterization`. -/
theorem voronoi_region_iff {d k m : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (ρ r : Fin k → ℝ)
    (D : Fin k → Fin m → EuclideanSpace ℝ (Fin d)) (S : Finset (Fin k))
    (y : EuclideanSpace ℝ (Fin d))
    (hmeta : ExactVoronoiMetadataConsistent D c ρ) (hm : 4 ≤ m)
    (hsep : ∀ j ∉ S, ∀ i ≠ j, 2 * r j ≤ ‖c i - c j‖)
    (hρr : ∀ j ∉ S, 2 * ρ j ≤ ((m : ℝ) - 2) * r j)
    (hy : ∃ i ∈ S, ∃ t, D i t = y) (hbest : ∀ i ∈ S, ∀ t, ‖q - y‖ ≤ ‖q - D i t‖) :
    (∃ R : RuleOn (m := m) q (fun D => ExactVoronoiMetadataConsistent D c ρ), R.stop D S) ↔
      ∀ j ∉ S, ∀ x, ‖x - c j‖ ≤ ρ j → (∀ i, ‖x - c j‖ ≤ ‖x - c i‖) → ‖q - y‖ ≤ ‖q - x‖ :=
  IndexRecall.Stopping.voronoi_region_characterization q c ρ r D S y hmeta hm hsep hρr hy hbest

/-- **Fixed versus per-query budget, balanced totals.** -/
theorem fixed_vs_oracle_balanced (k a b : ℕ) (hk : 2 ≤ k) (hb : 1 ≤ b) :
    ↑(IndexRecall.Stopping.balancedFixedWork k a b) /
        ↑(IndexRecall.Stopping.balancedOracleWork k a b) =
      IndexRecall.Stopping.balancedRatio k a b ∧
    (∀ ε > 0, ∃ a₀, ∀ (a : ℕ), a₀ ≤ a →
      ((k : ℝ) + 1) / 2 - ε < ↑(IndexRecall.Stopping.balancedFixedWork k a b) /
        ↑(IndexRecall.Stopping.balancedOracleWork k a b)) ∧
    ↑(IndexRecall.Stopping.balancedFixedWork k a 1) /
        ↑(IndexRecall.Stopping.balancedOracleWork k a 1) =
      ((a : ℝ) + 1) * ((k : ℝ) + 1) / (2 * (a : ℝ) + (k : ℝ) + 1) :=
  IndexRecall.Stopping.fixed_vs_oracle_balanced_gap k a b hk hb

open scoped Classical in
/-- **The balanced totals come from one router** (conditional on easy/hard queries). -/
theorem fixed_vs_perquery {ι τ Q : Type*} [Fintype ι] [Fintype τ]
    (score : Q → ι → ℝ) (pointScore : Q → ι × τ → ℝ) (ans : Q → ι × τ)
    (hinj : ∀ q, Function.Injective (score q))
    (hmin : ∀ q, ∀ b ≠ ans q, pointScore q (ans q) < pointScore q b)
    (easy hard : Finset Q) (hdisj : Disjoint easy hard) (hne : hard.Nonempty)
    (heasy : ∀ q ∈ easy, IndexRecall.FlatScan.rank (score q) (ans q).1 = 1)
    (hhard : ∀ q ∈ hard, IndexRecall.FlatScan.rank (score q) (ans q).1 = Fintype.card ι) :
    (∀ p, (∀ q ∈ easy ∪ hard, IndexRecall.FlatScan.Returns (pointScore q) (score q) p (ans q)) →
        Fintype.card ι ≤ p) ∧
      (∑ q ∈ easy ∪ hard, IndexRecall.FlatScan.work τ (score q) (Fintype.card ι)) =
        (easy.card + hard.card) * (Fintype.card ι + Fintype.card ι * Fintype.card τ) ∧
      (∑ q ∈ easy ∪ hard,
          IndexRecall.FlatScan.work τ (score q) (IndexRecall.FlatScan.rank (score q) (ans q).1)) =
        easy.card * (Fintype.card ι + Fintype.card τ) +
          hard.card * (Fintype.card ι + Fintype.card ι * Fintype.card τ) :=
  IndexRecall.FlatScan.fixed_vs_perquery_along_router score pointScore ans hinj hmin easy hard
    hdisj hne heasy hhard

/-! ## Routing gaps (statements use the definitions of the cited files) -/

/-- `IVFGap.lean`: one-dimensional gap family. -/
theorem gap_family_total_ratio {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq : IndexRecall.GapFamily.QueryInRange k q) :
    have ratio :=
      (IndexRecall.GapFamily.distanceWork (IndexRecall.GapFamily.mean (IndexRecall.GapFamily.site (k := k))) q k
          : ℝ) /
        (IndexRecall.GapFamily.distanceWork
          (IndexRecall.GapFamily.mean (IndexRecall.GapFamily.swapped hk)) q 1 : ℝ);
    (k : ℝ) - 1 / 1024 < ratio ∧ ratio < k :=
  IndexRecall.GapFamily.total_ratio hk hq

/-- `PlanarIVF.lean`: planar gap family. -/
theorem planar_total_ratio {s : ℕ} (hs : 2 ≤ s) (i : Fin s) :
    ↑(IndexRecall.PlanarGap.distanceWork (IndexRecall.PlanarGap.mean IndexRecall.PlanarGap.site) i (s + 1)) /
        ↑(IndexRecall.PlanarGap.distanceWork (IndexRecall.PlanarGap.mean IndexRecall.PlanarGap.swapped) i 1) =
      1 + (↑(IndexRecall.PlanarGap.size s) : ℝ) / 4 :=
  IndexRecall.PlanarGap.total_ratio hs i

/-- `SphericalIVF.lean`: the cosine gap on the unique optimal spherical k-means index. -/
theorem cosine_gap (k : ℕ) (hk : 2 ≤ k) :
    ∃ (x : Fin k × Fin k → IndexRecall.SphericalGap.Vectors.Space k)
      (q : IndexRecall.SphericalGap.Vectors.Space k) (z : Fin k),
      IndexRecall.SphericalGap.CosineGap x q z :=
  IndexRecall.SphericalGap.cosine_gap k hk

/-- `ManyQueryIVF.lean`. -/
theorem many_query_ivf_gap {k : ℕ} (hk : 2 ≤ k) :
    IndexRecall.SphericalGap.ManyQuery.Gap
      (IndexRecall.SphericalGap.ManyQuery.site (k := k)
        (IndexRecall.SphericalGap.ManyQuery.perturbationRadius k)) :=
  IndexRecall.SphericalGap.many_query_ivf_gap hk

/-- `EMeansSeedLimit.lean`: the seed probability tends to `1/e`. -/
theorem seed_probability_limit :
    Filter.Tendsto IndexRecall.SphericalGap.EMeans.seedProbability Filter.atTop
      (nhds (Real.exp (-1))) :=
  IndexRecall.SphericalGap.EMeans.tendsto_seedProbability

/-- `PlanarIVF.lean`: the flat-scan work cap is `(1 + √N)/2` and sharp. -/
theorem balanced_work_cap_sharp {k B p t : ℕ} (hk : 0 < k) (hB : 0 < B) (hp : p ≤ k)
    (ht : 1 ≤ t) (u : ℝ) (hu : 0 ≤ u) (hN : u ^ 2 = ↑k * ↑B + 1) :
    ((k : ℝ) + ↑p * ↑B) / (↑k + ↑t * ↑B) ≤ (1 + u) / 2 :=
  IndexRecall.FlatScan.balanced_work_cap_sharp hk hB hp ht u hu hN

theorem sharp_cap_gap {k : ℕ} (hk : 0 < k) :
    (1 + √((k : ℝ) * k + 1)) / 2 - ((k : ℝ) + 1) / 2 < 1 / (4 * (k : ℝ)) :=
  IndexRecall.FlatScan.sharp_cap_gap hk

/-- `Lloyd.lean`. -/
theorem lloyd_sharp_ratio {R : ℝ} (hR : 1 ≤ R) : IsGreatest (Lloyd.fixedPointRatios R) (Lloyd.B R) :=
  Lloyd.sharp_ratio hR

end Headline
