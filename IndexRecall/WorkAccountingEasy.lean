import IndexRecall.WorkAccounting
import IndexRecall.SphericalIVF

/-! # Easy queries on the cosine-gap index

`FlatScan.fixed_vs_perquery_along_router` is conditional: it assumes queries whose
answer lies in the router's first list ("easy") and queries whose answer lies in its
last list ("hard").  `SphericalGap.cosine_gap_near` supplies one hard query (`query k`)
for the normalized-mean router on the unique optimal spherical k-means index
`site z t`.  This file supplies the easy queries on the same index and so makes the
fixed-versus-per-query totals unconditional for that construction.

The easy query for an address `r ≠ (z, z)` is the unit vector on the address axis of
`r`.  Only document `r` has a nonzero coordinate there (`2t/(1+t²) > 0`), so `r` is
the unique best document, and only the row sum of list `r.1` has a positive
coordinate there, so the normalized mean of `r.1` ranks strictly first.

At the hard query the lists other than the answer's list tie (they are symmetric),
so the injectivity hypothesis of `fixed_vs_perquery_along_router` fails there.
`fixed_vs_perquery_strict` is the same statement with strict first/last hypotheses
instead of injectivity plus a rank condition.
-/

noncomputable section
open scoped InnerProductSpace Classical

namespace IndexRecall.FlatScan

variable {ι τ Q : Type*} [Fintype ι] [Fintype τ]

/-- If list `i` is strictly first, the budget at its rank opens only `i`. -/
theorem work_rank_first {score : ι → ℝ} {i : ι} (h : ∀ j ≠ i, score i < score j) :
    work τ score (rank score i) = Fintype.card ι + Fintype.card τ := by
  have hp : probed score 1 = {i} := by
    ext j
    simp only [probed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · simp [hj, rank_first h]
    · have hpos : 0 < (Finset.univ.filter (fun l => score l < score j)).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j hj⟩⟩
      simp only [hj, iff_false, not_le, rank]
      omega
  rw [rank_first h]
  simp [work, candidates, hp]

/-- If list `i` is strictly last, the budget at its rank opens every list. -/
theorem work_rank_last {score : ι → ℝ} {i : ι} (h : ∀ j ≠ i, score j < score i) :
    work τ score (rank score i) = Fintype.card ι + Fintype.card ι * Fintype.card τ := by
  rw [rank_last h, work_full]

/-- **Fixed probe count versus per-query budget, strict form.**  As
`fixed_vs_perquery_along_router`, with the hypotheses "distinct list scores and rank 1
(resp. last)" replaced by "the answer's list is strictly first (resp. strictly last)";
ties among the other lists are allowed. -/
theorem fixed_vs_perquery_strict
    (score : Q → ι → ℝ) (pointScore : Q → ι × τ → ℝ) (ans : Q → ι × τ)
    (hmin : ∀ q, ∀ b ≠ ans q, pointScore q (ans q) < pointScore q b)
    (easy hard : Finset Q) (hdisj : Disjoint easy hard) (hne : hard.Nonempty)
    (heasy : ∀ q ∈ easy, ∀ i ≠ (ans q).1, score q (ans q).1 < score q i)
    (hhard : ∀ q ∈ hard, ∀ i ≠ (ans q).1, score q i < score q (ans q).1) :
    (∀ p, (∀ q ∈ easy ∪ hard, Returns (pointScore q) (score q) p (ans q)) →
        Fintype.card ι ≤ p) ∧
      (∑ q ∈ easy ∪ hard, work τ (score q) (Fintype.card ι)) =
        (easy.card + hard.card) * (Fintype.card ι + Fintype.card ι * Fintype.card τ) ∧
      (∑ q ∈ easy ∪ hard, work τ (score q) (rank (score q) (ans q).1)) =
        easy.card * (Fintype.card ι + Fintype.card τ) +
          hard.card * (Fintype.card ι + Fintype.card ι * Fintype.card τ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hret
    obtain ⟨q, hq⟩ := hne
    exact (returns_iff (score q) p (ans q) (hmin q) (rank_last (hhard q hq))).mp
      (hret q (Finset.mem_union_right _ hq))
  · simp only [work_full, Finset.sum_const, smul_eq_mul, Finset.card_union_of_disjoint hdisj]
  · rw [Finset.sum_union hdisj]
    have he : ∀ q ∈ easy, work τ (score q) (rank (score q) (ans q).1) =
        Fintype.card ι + Fintype.card τ := fun q hq => work_rank_first (heasy q hq)
    have hh : ∀ q ∈ hard, work τ (score q) (rank (score q) (ans q).1) =
        Fintype.card ι + Fintype.card ι * Fintype.card τ := fun q hq => work_rank_last (hhard q hq)
    rw [Finset.sum_congr rfl he, Finset.sum_congr rfl hh]
    simp only [Finset.sum_const, smul_eq_mul]

end IndexRecall.FlatScan

namespace IndexRecall.SphericalGap.EasyQueries

open Vectors

variable {k : ℕ}

/-- The easy query for address `r`: the unit vector on the address axis of `r`. -/
def addressQuery (r : Fin k × Fin k) : Space k := EuclideanSpace.single (some (.inr r)) 1

theorem addressQuery_unit (r : Fin k × Fin k) : ‖addressQuery r‖ = 1 := by
  simp [addressQuery]

private theorem tip_eq (z : Fin k) :
    tip z = EuclideanSpace.single none (1 / 2 : ℝ) +
      EuclideanSpace.single (some (.inl z)) (Real.sqrt 3 / 2) := rfl

private theorem anchor_eq (z i : Fin k) :
    anchor z i = EuclideanSpace.single none (if i = z then (0 : ℝ) else 2 / 5) +
      EuclideanSpace.single (some (.inl i)) (if i = z then (1 : ℝ) else Real.sqrt 21 / 5) :=
  rfl

private theorem site_of_ne (z : Fin k) (ε : ℝ) {p : Fin k × Fin k} (hp : p ≠ (z, z)) :
    site z ε p = ((1 - ε ^ 2) / (1 + ε ^ 2)) • anchor z p.1 +
      (2 * ε / (1 + ε ^ 2)) • EuclideanSpace.single (some (.inr p)) (1 : ℝ) := by
  rw [site, if_neg hp]
  rfl

/-- Only document `r` (if it is not the tip) has a nonzero address-`r` coordinate. -/
theorem addressQuery_site (z : Fin k) (ε : ℝ) (r p : Fin k × Fin k) :
    ⟪addressQuery r, site z ε p⟫_ℝ =
      if p ≠ (z, z) ∧ p = r then 2 * ε / (1 + ε ^ 2) else 0 := by
  rw [addressQuery, EuclideanSpace.inner_single_left]
  by_cases hp : p = (z, z)
  · subst hp
    simp [site_tip, tip_eq]
  · rw [site_of_ne z ε hp, anchor_eq]
    by_cases hr : p = r
    · subst hr
      simp [hp]
    · simp [hp, hr, Ne.symm hr]

theorem addressQuery_rowSum (z : Fin k) (ε : ℝ) (r : Fin k × Fin k) (i : Fin k) :
    ⟪addressQuery r, rowSum (site z ε) i⟫_ℝ =
      if r ≠ (z, z) ∧ r.1 = i then 2 * ε / (1 + ε ^ 2) else 0 := by
  rw [rowSum, inner_sum]
  simp_rw [addressQuery_site]
  by_cases h : r ≠ (z, z) ∧ r.1 = i
  · obtain ⟨h1, rfl⟩ := h
    rw [Finset.sum_eq_single r.2]
    · simp [h1]
    · intro j _ hj
      have : (r.1, j) ≠ r := fun he => hj (congrArg Prod.snd he)
      simp [this]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨h2 ▸ h1, (congrArg Prod.fst h2).symm⟩

theorem across_pos {ε : ℝ} (hε : 0 < ε) : 0 < 2 * ε / (1 + ε ^ 2) := by positivity

/-- At the easy query of `r ≠ (z, z)`, document `r` is the unique best document. -/
theorem easy_point (z : Fin k) {ε : ℝ} (hε : 0 < ε) {r : Fin k × Fin k} (hr : r ≠ (z, z))
    (b : Fin k × Fin k) (hb : b ≠ r) :
    ⟪addressQuery r, site z ε b⟫_ℝ < ⟪addressQuery r, site z ε r⟫_ℝ := by
  rw [addressQuery_site, addressQuery_site, if_neg (fun h => hb h.2), if_pos ⟨hr, rfl⟩]
  exact across_pos hε

theorem rowSum_ne_zero {x : Fin k × Fin k → Space k} {q : Space k} {z : Fin k}
    (h : CosineGap x q z) (i : Fin k) : rowSum x i ≠ 0 := by
  intro h0
  have := h.optimum.unit_centers i
  simp [meanDirection, unitDir, h0] at this

/-- At the easy query of `r ≠ (z, z)`, the normalized mean of list `r.1` ranks strictly
first. -/
theorem easy_list (z : Fin k) {ε : ℝ} (hε : 0 < ε) (h : CosineGap (site z ε) (query k) z)
    {r : Fin k × Fin k} (hr : r ≠ (z, z)) (i : Fin k) (hi : i ≠ r.1) :
    ⟪addressQuery r, meanDirection (site z ε) i⟫_ℝ <
      ⟪addressQuery r, meanDirection (site z ε) r.1⟫_ℝ := by
  simp only [meanDirection, unitDir, real_inner_smul_right, addressQuery_rowSum]
  rw [if_neg (fun h' => hi h'.2.symm), if_pos (by simp [hr]), mul_zero]
  have hn : 0 < ‖rowSum (site z ε) r.1‖ := norm_pos_iff.mpr (rowSum_ne_zero h r.1)
  exact mul_pos (inv_pos.mpr hn) (across_pos hε)

/-- Queries of a workload with `a` easy and `b` hard queries: easy query `s` is the
address query of `e s`, every hard query is `query k`. -/
def workloadQuery {a b : ℕ} (e : Fin a → Fin k × Fin k) : Fin a ⊕ Fin b → Space k :=
  Sum.elim (fun s => addressQuery (e s)) (fun _ => query k)

/-- Their answers: `e s` for easy query `s`, the tip `(z, z)` for every hard query. -/
def workloadAnswer {a b : ℕ} (z : Fin k) (e : Fin a → Fin k × Fin k) :
    Fin a ⊕ Fin b → Fin k × Fin k :=
  Sum.elim e (fun _ => (z, z))

/-- **The fixed-versus-per-query gap on the cosine-gap index, unconditionally.**
For every `k ≥ 2` and `z`, there is `t > 0` such that the index `x = site z t` has the
cosine gap at the hard query `query k` (`CosineGap`, so its `Prod.fst` partition is
the unique optimal spherical k-means index), and for every workload of `a` easy
queries (address queries of any addresses `e s ≠ (z, z)`, repetitions allowed) and
`b ≥ 1` hard queries, with the normalized-mean router `-⟪q, meanDirection x i⟫`
and point scores `-⟪q, x p⟫`:
* every query has a unique best document, the easy queries' answer lists are ranked
  strictly first and the hard queries' strictly last;
* a fixed budget `p` returns every answer iff `k ≤ p`;
* the fixed total at `p = k` is `balancedFixedWork k a b = (a+b)(k + k²)`;
* the per-query total (each query probes up to its answer's rank) is
  `balancedOracleWork k a b = a(k + k) + b(k + k²)`;
* their ratio is `balancedRatio k a b`, which tends to `(k+1)/2` as `a → ∞`
  (`Stopping.fixed_vs_oracle_balanced_gap`). -/
theorem cosine_gap_fixed_vs_perquery (k : ℕ) (hk : 2 ≤ k) (z : Fin k) :
    ∃ t : ℝ, 0 < t ∧ CosineGap (site z t) (query k) z ∧
      ∀ (a b : ℕ) (e : Fin a → Fin k × Fin k), (∀ s, e s ≠ (z, z)) → 1 ≤ b →
        let x := site z t
        let qs := workloadQuery (b := b) e
        let ans := workloadAnswer (b := b) z e
        let router := fun s i => -⟪qs s, meanDirection x i⟫_ℝ
        let pointScore := fun s p => -⟪qs s, x p⟫_ℝ
        (∀ s, ‖qs s‖ = 1) ∧
        (∀ s, ∀ p ≠ ans s, pointScore s (ans s) < pointScore s p) ∧
        (∀ s, ∀ i ≠ (ans (.inl s)).1, router (.inl s) (ans (.inl s)).1 < router (.inl s) i) ∧
        (∀ s, ∀ i ≠ (ans (.inr s)).1, router (.inr s) i < router (.inr s) (ans (.inr s)).1) ∧
        (∀ p, (∀ s, FlatScan.Returns (pointScore s) (router s) p (ans s)) ↔ k ≤ p) ∧
        (∑ s, FlatScan.work (Fin k) (router s) k) = Stopping.balancedFixedWork k a b ∧
        (∑ s, FlatScan.work (Fin k) (router s) (FlatScan.rank (router s) (ans s).1)) =
          Stopping.balancedOracleWork k a b ∧
        ((∑ s, FlatScan.work (Fin k) (router s) k : ℕ) : ℝ) /
            ((∑ s, FlatScan.work (Fin k) (router s)
              (FlatScan.rank (router s) (ans s).1) : ℕ) : ℝ) =
          Stopping.balancedRatio k a b := by
  obtain ⟨t, ht, htpos⟩ := ((cosine_gap_near hk z).and self_mem_nhdsWithin).exists
  refine ⟨t, htpos, ht, ?_⟩
  intro a b e he hb x qs ans router pointScore
  have hunit : ∀ s, ‖qs s‖ = 1 := by
    rintro (s | s)
    · exact addressQuery_unit _
    · exact query_unit k
  have hmin : ∀ s, ∀ p ≠ ans s, pointScore s (ans s) < pointScore s p := by
    rintro (s | s) p hp
    · exact neg_lt_neg (easy_point z htpos (he s) p hp)
    · exact neg_lt_neg (show ⟪query k, site z t p⟫_ℝ < ⟪query k, site z t (z, z)⟫_ℝ by
        linarith [ht.margin p hp])
  have heasy : ∀ s, ∀ i ≠ (ans (.inl s)).1,
      router (.inl s) (ans (.inl s)).1 < router (.inl s) i := by
    intro s i hi
    exact neg_lt_neg (easy_list z htpos ht (he s) i hi)
  have hhard : ∀ s, ∀ i ≠ (ans (.inr s)).1,
      router (.inr s) i < router (.inr s) (ans (.inr s)).1 := by
    intro s i hi
    exact neg_lt_neg (ht.mean_last i hi)
  have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
  have hret : ∀ p, (∀ s, FlatScan.Returns (pointScore s) (router s) p (ans s)) ↔ k ≤ p := by
    intro p
    constructor
    · intro h
      have := (FlatScan.returns_iff (router (.inr ⟨0, by omega⟩)) p _ (hmin _)
        (FlatScan.rank_last (hhard ⟨0, by omega⟩))).mp (h _)
      rwa [hcard] at this
    · rintro hp (s | s)
      · exact (FlatScan.returns_iff _ p _ (hmin _) (FlatScan.rank_first (heasy s))).mpr
          (by omega)
      · exact (FlatScan.returns_iff _ p _ (hmin _) (FlatScan.rank_last (hhard s))).mpr
          (by rw [hcard]; exact hp)
  have hfixed : (∑ s, FlatScan.work (Fin k) (router s) k) = Stopping.balancedFixedWork k a b := by
    have hw : ∀ s, FlatScan.work (Fin k) (router s) k = k + k * k := by
      intro s
      have := FlatScan.work_full (τ := Fin k) (router s)
      rwa [hcard] at this
    simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      smul_eq_mul, Stopping.balancedFixedWork]
  have horacle : (∑ s, FlatScan.work (Fin k) (router s) (FlatScan.rank (router s) (ans s).1)) =
      Stopping.balancedOracleWork k a b := by
    rw [Fintype.sum_sum_type]
    have h1 : ∀ s, FlatScan.work (Fin k) (router (.inl s))
        (FlatScan.rank (router (.inl s)) (ans (.inl s)).1) = k + k := by
      intro s
      have := FlatScan.work_rank_first (τ := Fin k) (heasy s)
      rwa [hcard] at this
    have h2 : ∀ s, FlatScan.work (Fin k) (router (.inr s))
        (FlatScan.rank (router (.inr s)) (ans (.inr s)).1) = k + k * k := by
      intro s
      have := FlatScan.work_rank_last (τ := Fin k) (hhard s)
      rwa [hcard] at this
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Stopping.balancedOracleWork]
  refine ⟨hunit, hmin, heasy, hhard, hret, hfixed, horacle, ?_⟩
  rw [hfixed, horacle]
  exact Stopping.balanced_ratio_eq k a b hk hb

end IndexRecall.SphericalGap.EasyQueries
