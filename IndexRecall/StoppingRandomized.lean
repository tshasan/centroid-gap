import IndexRecall.StoppingExact

/-! # Price of certainty for randomized (Monte Carlo) stopping rules

`price_of_certainty_exact_top` says every *deterministic* exact top-`n` rule opens all
`k` lists on `DD`.  This file extends it to randomized rules that may err with
probability `δ` on each input, by a Yao-style twin argument.

**Model.**  A deterministic (possibly adaptive) rule is a map `run : D ↦ S` from
databases to the set of opened lists, such that on two databases of the class that
agree on the opened lists `run D` the rule opens the same lists (`RunOn.agree`): an
adaptive reader that chooses the next list from what it has seen follows the same
path on both.  Correctness is *not* required.  A randomized rule is a finite family
`A : ι → RunOn q P` with weights `w i ≥ 0`, `∑ w i = 1` (a randomized algorithm with a
finite random seed).  It is a Monte Carlo top-`n` rule with error `δ` on the twin
family if on each twin input it returns a true top-`n` with probability `≥ 1 - δ`.

**Twins.**  `twin 0 = DD` and `twin j = DavE j` for `j ≠ 0`.  All `k` twins lie in the
strongest metadata class, and `twin j` agrees with `DD` off list `j`.  A deterministic
run that skips the set `M` of lists on `DD` errs on every `twin j`, `j ∈ M`: so it errs
on at least `k - |run DD|` of the `k` twins (`twin_errors_ge`).  Averaging,
`k - E|run DD| ≤ ∑_j P(err on twin j) ≤ k δ`.

**Results** (`randomized_price_of_certainty`): on `DD`, where the oracle opens one list,
* `E[lists opened] ≥ k (1 - δ)`;
* `P(all k lists opened) ≥ 1 - k δ`.

Both bounds are sharp for the twin hypothesis (`δ ≤ 1/k`; not formalized): with
probability `δ` open lists `1, …, k-1` and open list `0` only if one of them differs
from `DD` (errs only on `DD`); with probability `(k-1)δ` skip one uniformly random list
`j ≠ 0` (errs only on `twin j`); otherwise open everything.  Each twin sees error
exactly `δ`, and on `DD` the rule misses `kδ` lists in expectation.  So the guess
`E ≥ (1 - δ)(k - 1) + 1` is false, and `(1 - 2δ)(k - 1)` is weaker than what holds.
-/

noncomputable section
open scoped InnerProductSpace

namespace IndexRecall.Stopping

/-- A deterministic, possibly adaptive, stopping rule on the class `P`: `run D` is the
set of lists it opens on `D`, and it opens the same lists on any database of the class
that agrees with `D` on those lists.  It need not be correct. -/
structure RunOn {d k m : ℕ} (q : Vec d) (P : (Fin k → Fin m → Vec d) → Prop) where
  run : (Fin k → Fin m → Vec d) → Finset (Fin k)
  agree : ∀ D D', P D → P D' → AgreeOnOpened D D' (run D) → run D' = run D

/-- Probability that the randomized rule `(w, A)` returns a true top-`n` on `D`. -/
def successProb {d k m : ℕ} {ι : Type*} [Fintype ι] (q : Vec d)
    {P : (Fin k → Fin m → Vec d) → Prop} (n : ℕ) (w : ι → ℝ) (A : ι → RunOn q P)
    (D : Fin k → Fin m → Vec d) : ℝ := by
  classical exact ∑ i, if PrefixExactTop q D ((A i).run D) n then w i else 0

/-- Expected number of lists the randomized rule `(w, A)` opens on `D`. -/
def expectedOpened {d k m : ℕ} {ι : Type*} [Fintype ι] {q : Vec d}
    {P : (Fin k → Fin m → Vec d) → Prop} (w : ι → ℝ) (A : ι → RunOn q P)
    (D : Fin k → Fin m → Vec d) : ℝ :=
  ∑ i, w i * ((A i).run D).card

/-- Probability that the randomized rule `(w, A)` opens every list on `D`. -/
def openAllProb {d k m : ℕ} {ι : Type*} [Fintype ι] {q : Vec d}
    {P : (Fin k → Fin m → Vec d) → Prop} (w : ι → ℝ) (A : ι → RunOn q P)
    (D : Fin k → Fin m → Vec d) : ℝ := by
  classical exact ∑ i, if (A i).run D = Finset.univ then w i else 0

/-- The twin family: `DD` and its `k - 1` one-list modifications `DavE j`. -/
def twin {k : ℕ} [NeZero k] (j : Fin k) : Fin k → Fin k → Vec k :=
  if j = 0 then DD else DavE j

theorem twin_strong {k : ℕ} [NeZero k] (hk : 3 ≤ k) (j : Fin k) : StrongClass k (twin j) := by
  unfold twin
  split_ifs with hj
  · exact DD_exact_metadata hk
  · exact DavE_exact_metadata hk hj

/-- With list `0` unopened, the opened lists of `DD` hold no true top-`n` (`n ≥ 1`). -/
theorem DD_not_top_of_zero_not_mem {k : ℕ} [NeZero k] (hk : 3 ≤ k) {n : ℕ} (hn1 : 1 ≤ n)
    (S : Finset (Fin k)) (h0 : (0 : Fin k) ∉ S) :
    ¬ PrefixExactTop (0 : Vec k) DD S n := by
  intro hex
  have h := hex 0 h0 ⟨1, by omega⟩
  rw [filter_card_eq_zero _ _ S _ (fun i hi t => by
    have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
    rw [zero_sub, norm_neg, zero_sub, norm_neg, DD_zero, DD_of_ne hi0]
    exact (list0_z1_norm_lt_six_fifths hk).trans (listJD_norm_gt_six_fifths hk hi0 t))] at h
  omega

/-- With list `j ≠ 0` unopened, the opened lists of `DavE j` hold no true top-`n`. -/
theorem DavE_not_top_of_not_mem {k : ℕ} [NeZero k] (hk : 3 ≤ k) {n : ℕ} (hn1 : 1 ≤ n)
    {j : Fin k} (hj : j ≠ 0) (S : Finset (Fin k)) (hjS : j ∉ S) :
    ¬ PrefixExactTop (0 : Vec k) (DavE j) S n := by
  intro hex
  have h := hex j hjS 0
  rw [filter_card_eq_zero _ _ S _ (fun i hi t => by
    have hij : i ≠ j := fun h => hjS (h ▸ hi)
    rw [DavE_self, zero_sub, norm_neg, advPointE_norm_zero hj]
    exact DavE_other_norm_gt hk hij t)] at h
  omega

/-- `twin j` agrees with `DD` on every list other than `j`. -/
theorem twin_agree {k : ℕ} [NeZero k] {j : Fin k} {S : Finset (Fin k)} (hjS : j ∉ S) :
    AgreeOnOpened DD (twin j) S := by
  intro i hiS t
  unfold twin
  split_ifs with hj
  · rfl
  · have hij : i ≠ j := fun h => hjS (h ▸ hiS)
    rw [DavE_of_ne hij]

/-- **Deterministic core.**  A run that skips list `j` on `DD` fails on `twin j`. -/
theorem twin_error_of_not_mem {k : ℕ} [NeZero k] (hk : 3 ≤ k) {n : ℕ} (hn1 : 1 ≤ n)
    {P : (Fin k → Fin k → Vec k) → Prop} (hP : ∀ D, StrongClass k D → P D)
    (A : RunOn (m := k) (0 : Vec k) P) {j : Fin k} (hj : j ∉ A.run DD) :
    ¬ PrefixExactTop (0 : Vec k) (twin j) (A.run (twin j)) n := by
  have hrun : A.run (twin j) = A.run DD :=
    A.agree DD (twin j) (hP _ (DD_exact_metadata hk)) (hP _ (twin_strong hk j)) (twin_agree hj)
  rw [hrun]
  by_cases hj0 : j = 0
  · subst hj0
    simpa [twin] using DD_not_top_of_zero_not_mem hk hn1 _ hj
  · simpa [twin, hj0] using DavE_not_top_of_not_mem hk hn1 hj0 _ hj

open Classical in
/-- A deterministic run errs on at least `k - |run DD|` of the `k` twins. -/
theorem twin_errors_ge {k : ℕ} [NeZero k] (hk : 3 ≤ k) {n : ℕ} (hn1 : 1 ≤ n)
    {P : (Fin k → Fin k → Vec k) → Prop} (hP : ∀ D, StrongClass k D → P D)
    (A : RunOn (m := k) (0 : Vec k) P) :
    (k : ℝ) - (A.run DD).card ≤
      ∑ j : Fin k, (if PrefixExactTop (0 : Vec k) (twin j) (A.run (twin j)) n then 0 else 1) := by
  classical
  have hsub : (Finset.univ \ A.run DD) ⊆ Finset.univ.filter
      (fun j => ¬ PrefixExactTop (0 : Vec k) (twin j) (A.run (twin j)) n) := by
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
    simpa using twin_error_of_not_mem hk hn1 hP A hj
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ_diff, Fintype.card_fin] at hcard
  have hle : (A.run DD).card ≤ k := by
    simpa using Finset.card_le_univ (A.run DD)
  have hsum : (∑ j : Fin k, (if PrefixExactTop (0 : Vec k) (twin j) (A.run (twin j)) n
      then (0 : ℝ) else 1)) = (Finset.univ.filter
      (fun j => ¬ PrefixExactTop (0 : Vec k) (twin j) (A.run (twin j)) n)).card := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
  rw [hsum]
  have : ((k - (A.run DD).card : ℕ) : ℝ) = (k : ℝ) - (A.run DD).card := by
    rw [Nat.cast_sub hle]
  rw [← this]
  exact_mod_cast hcard

/-- **Randomized price of certainty.**  For `k ≥ 3` and `1 ≤ n ≤ k - 1`: list `0` of
`DD` holds a true top-`n` of `q = 0` (the oracle opens one list), all `k` twins lie in
the strongest metadata class (exact means, exact radii, Voronoi membership, distinct
points), and every randomized adaptive rule on a class containing it, given by
weights `w ≥ 0` summing to `1` over deterministic runs `A`, that returns a true top-`n`
with probability `≥ 1 - δ` on each of the `k` twins satisfies on `DD`:
`E[lists opened] ≥ k (1 - δ)` and `P(all k lists opened) ≥ 1 - k δ`. -/
theorem randomized_price_of_certainty {k : ℕ} [NeZero k] (hk : 3 ≤ k) (n : ℕ)
    (hn1 : 1 ≤ n) (hnk : n ≤ k - 1)
    (P : (Fin k → Fin k → Vec k) → Prop) (hP : ∀ D, StrongClass k D → P D)
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (A : ι → RunOn (m := k) (0 : Vec k) P)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (δ : ℝ)
    (hsucc : ∀ j : Fin k, 1 - δ ≤ successProb (0 : Vec k) n w A (twin j)) :
    PrefixExactTop (0 : Vec k) DD ({0} : Finset (Fin k)) n ∧
      (∀ j : Fin k, StrongClass k (twin j)) ∧
      (k : ℝ) * (1 - δ) ≤ expectedOpened w A DD ∧
      1 - (k : ℝ) * δ ≤ openAllProb w A DD := by
  classical
  have horacle := (price_of_certainty_exact_top hk n hn1 hnk P hP).2.1
  -- Error indicator of run `i` on twin `j`.
  set err : ι → Fin k → ℝ := fun i j =>
    if PrefixExactTop (0 : Vec k) (twin j) ((A i).run (twin j)) n then 0 else 1 with herr
  -- Each twin: error probability `≤ δ`.
  have herrj : ∀ j, ∑ i, w i * err i j ≤ δ := by
    intro j
    have h := hsucc j
    have hsplit : ∀ i, w i * err i j = w i -
        (if PrefixExactTop (0 : Vec k) (twin j) ((A i).run (twin j)) n then w i else 0) := by
      intro i; simp only [herr]; split_ifs <;> ring
    simp only [successProb] at h
    rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_sub_distrib, hw1]
    convert (by linarith : 1 - (∑ i, if PrefixExactTop (0 : Vec k) (twin j)
      ((A i).run (twin j)) n then w i else 0) ≤ δ)
  -- Missing lists on `DD`, averaged, are at most `k δ`.
  have hmiss : ∑ i, w i * ((k : ℝ) - ((A i).run DD).card) ≤ (k : ℝ) * δ := by
    calc ∑ i, w i * ((k : ℝ) - ((A i).run DD).card)
        ≤ ∑ i, w i * ∑ j, err i j :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
            (twin_errors_ge hk hn1 hP (A i)) (hw0 i))
      _ = ∑ j, ∑ i, w i * err i j := by
          simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _j : Fin k, δ := Finset.sum_le_sum (fun j _ => herrj j)
      _ = (k : ℝ) * δ := by simp
  have hmiss' : ∑ i, w i * ((k : ℝ) - ((A i).run DD).card) =
      (k : ℝ) - expectedOpened w A DD := by
    simp only [expectedOpened, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  refine ⟨horacle, twin_strong hk, ?_, ?_⟩
  · rw [hmiss'] at hmiss
    linarith
  · -- `1 - [run = univ] ≤ k - |run|` for every run.
    have hind : ∀ i, w i - (if (A i).run DD = Finset.univ then w i else 0) ≤
        w i * ((k : ℝ) - ((A i).run DD).card) := by
      intro i
      split_ifs with hu
      · rw [hu, Finset.card_univ, Fintype.card_fin]; simp
      · have hlt : ((A i).run DD).card < k := by
          have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hu)
          simpa using this
        have hlt' : (((A i).run DD).card : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        nlinarith [hw0 i]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hind i)
    rw [Finset.sum_sub_distrib, hw1] at hsum
    simp only [openAllProb]
    linarith

end IndexRecall.Stopping
