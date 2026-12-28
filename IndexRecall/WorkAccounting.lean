import IndexRecall.FlatScan
import IndexRecall.Stopping

/-! # Fixed probe count versus a per-query budget along one router

`IndexRecall.Stopping.fixed_vs_oracle_balanced_gap` is arithmetic over the totals
`balancedFixedWork` and `balancedOracleWork`.  This file derives those totals from the
flat-scan semantics of `IndexRecall.FlatScan` (`rank`, `Returns`, `work`) for one index
and one router evaluated at every query of a workload.  The theorem is conditional:
it assumes `a` queries whose answer lies in the router's first list and `b ≥ 1` in its
last list.  `SphericalGap.cosine_gap` supplies queries of the second kind for the mean
router on the unique optimal spherical k-means index; queries of the first kind on that
index are not constructed here.
-/

noncomputable section
namespace IndexRecall.FlatScan
open scoped Classical

variable {ι τ Q : Type*} [Fintype ι] [Fintype τ]

theorem rank_le_card (score : ι → ℝ) (i : ι) : rank score i ≤ Fintype.card ι := by
  have hlt : (Finset.univ.filter (fun j => score j < score i)).card <
      (Finset.univ : Finset ι).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
      ⟨i, Finset.mem_univ _, by simp⟩)
  rw [Finset.card_univ] at hlt
  unfold rank
  omega

/-- Budget `card ι` opens every list. -/
theorem work_full (score : ι → ℝ) :
    work τ score (Fintype.card ι) = Fintype.card ι + Fintype.card ι * Fintype.card τ := by
  have hp : probed score (Fintype.card ι) = Finset.univ := by
    ext i
    simp [probed, rank_le_card]
  simp [work, candidates, hp, Finset.card_univ]

/-- **Fixed probe count versus per-query budget along one router.**  `score q` is the
router at query `q` (distinct scores), `pointScore q` the true point scores, `ans q`
the unique answer.  Easy queries have their answer's list ranked first, hard ones
ranked last.  Then (i) every fixed budget that returns every answer is at least
`card ι`; (ii) at that budget the total work is `(a + b)(card ι + card ι · card τ)`;
(iii) the per-query budget (the rank of the answer's list, along the same router)
costs `a (card ι + card τ) + b (card ι + card ι · card τ)`. -/
theorem fixed_vs_perquery_along_router
    (score : Q → ι → ℝ) (pointScore : Q → ι × τ → ℝ) (ans : Q → ι × τ)
    (hinj : ∀ q, Function.Injective (score q))
    (hmin : ∀ q, ∀ b ≠ ans q, pointScore q (ans q) < pointScore q b)
    (easy hard : Finset Q) (hdisj : Disjoint easy hard) (hne : hard.Nonempty)
    (heasy : ∀ q ∈ easy, rank (score q) (ans q).1 = 1)
    (hhard : ∀ q ∈ hard, rank (score q) (ans q).1 = Fintype.card ι) :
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
    exact (returns_iff (score q) p (ans q) (hmin q) (hhard q hq)).mp
      (hret q (Finset.mem_union_right _ hq))
  · simp only [work_full, Finset.sum_const, smul_eq_mul, Finset.card_union_of_disjoint hdisj]
  · rw [Finset.sum_union hdisj]
    have he : ∀ q ∈ easy, work τ (score q) (rank (score q) (ans q).1) =
        Fintype.card ι + Fintype.card τ := by
      intro q hq
      rw [work_at_rank τ (hinj q), heasy q hq, one_mul]
    have hh : ∀ q ∈ hard, work τ (score q) (rank (score q) (ans q).1) =
        Fintype.card ι + Fintype.card ι * Fintype.card τ := by
      intro q hq
      rw [work_at_rank τ (hinj q), hhard q hq]
    rw [Finset.sum_congr rfl he, Finset.sum_congr rfl hh]
    simp only [Finset.sum_const, smul_eq_mul]

/-- With `k` lists of `k` points the totals of `fixed_vs_perquery_along_router` are the
totals `balancedFixedWork` and `balancedOracleWork` used by
`Stopping.fixed_vs_oracle_balanced_gap`. -/
theorem fixed_vs_perquery_balanced (k : ℕ) (hι : Fintype.card ι = k) (hτ : Fintype.card τ = k)
    (score : Q → ι → ℝ) (pointScore : Q → ι × τ → ℝ) (ans : Q → ι × τ)
    (hinj : ∀ q, Function.Injective (score q))
    (hmin : ∀ q, ∀ b ≠ ans q, pointScore q (ans q) < pointScore q b)
    (easy hard : Finset Q) (hdisj : Disjoint easy hard) (hne : hard.Nonempty)
    (heasy : ∀ q ∈ easy, rank (score q) (ans q).1 = 1)
    (hhard : ∀ q ∈ hard, rank (score q) (ans q).1 = Fintype.card ι) :
    (∀ p, (∀ q ∈ easy ∪ hard, Returns (pointScore q) (score q) p (ans q)) → k ≤ p) ∧
      (∑ q ∈ easy ∪ hard, work τ (score q) k) =
        Stopping.balancedFixedWork k easy.card hard.card ∧
      (∑ q ∈ easy ∪ hard, work τ (score q) (rank (score q) (ans q).1)) =
        Stopping.balancedOracleWork k easy.card hard.card := by
  subst hι
  obtain ⟨h1, h2, h3⟩ := fixed_vs_perquery_along_router score pointScore ans hinj hmin
    easy hard hdisj hne heasy hhard
  rw [hτ] at h2 h3
  exact ⟨h1, h2, h3⟩

end IndexRecall.FlatScan
