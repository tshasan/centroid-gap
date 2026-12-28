import IndexRecall.StoppingExact

/-! # The price-of-certainty databases have rational coordinates

`price_of_certainty_exact` uses the database `DD` and, for each `j ≠ 0`, the
adversarial database `DavE j`, with centres `centroid` and radii `rhoD`.  This file
proves that every coordinate of every point of `DD` and of every `DavE j`, every
coordinate of every centre, and every radius is a rational number (the image of some
`r : ℚ` in `ℝ`).  Previously this was checked only in exact rational arithmetic by
`checks/check_exact_radius.py`.
-/

noncomputable section

namespace IndexRecall.Stopping

/-- `x` is the image of a rational number. -/
def IsRat (x : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = x

namespace IsRat

theorem zero : IsRat 0 := ⟨0, by simp⟩
theorem one : IsRat 1 := ⟨1, by simp⟩
theorem natCast (n : ℕ) : IsRat (n : ℝ) := ⟨n, by simp⟩
theorem ofNat (n : ℕ) [n.AtLeastTwo] : IsRat (OfNat.ofNat n : ℝ) :=
  ⟨OfNat.ofNat n, by simp⟩
theorem add {x y : ℝ} : IsRat x → IsRat y → IsRat (x + y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, by push_cast; rw [ha, hb]⟩
theorem sub {x y : ℝ} : IsRat x → IsRat y → IsRat (x - y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a - b, by push_cast; rw [ha, hb]⟩
theorem mul {x y : ℝ} : IsRat x → IsRat y → IsRat (x * y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a * b, by push_cast; rw [ha, hb]⟩
theorem div {x y : ℝ} : IsRat x → IsRat y → IsRat (x / y)
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a / b, by push_cast; rw [ha, hb]⟩
theorem inv {x : ℝ} : IsRat x → IsRat x⁻¹
  | ⟨a, ha⟩ => ⟨a⁻¹, by push_cast; rw [ha]⟩
theorem neg {x : ℝ} : IsRat x → IsRat (-x)
  | ⟨a, ha⟩ => ⟨-a, by push_cast; rw [ha]⟩
theorem ite {p : Prop} [Decidable p] {x y : ℝ} (hx : IsRat x) (hy : IsRat y) :
    IsRat (if p then x else y) := by
  split_ifs
  · exact hx
  · exact hy
theorem sum {α : Type*} (s : Finset α) (f : α → ℝ) (h : ∀ i ∈ s, IsRat (f i)) :
    IsRat (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsRat (fun _ _ => add) zero h

end IsRat

/-- Closes goals `IsRat e` for `e` built from `+ - * / ⁻¹`, `if`, numerals and `ℕ` casts. -/
macro "is_rat" : tactic => `(tactic| repeat' (first
  | exact IsRat.zero | exact IsRat.one | exact IsRat.natCast _ | exact IsRat.ofNat _
  | apply IsRat.ite | apply IsRat.add | apply IsRat.sub | apply IsRat.div | apply IsRat.mul
  | apply IsRat.inv | apply IsRat.neg))

variable {k : ℕ} [NeZero k]

theorem e_apply_isRat (i s : Fin k) : IsRat (e i s) := by
  have : e (k := k) i s = if s = i then 1 else 0 := by simp [e, EuclideanSpace.single_apply]
  rw [this]
  is_rat

theorem axis_combo_isRat (a b : ℝ) (ha : IsRat a) (hb : IsRat b) (i : Fin k) (s : Fin k) :
    IsRat ((a • e i + b • u : Vec k) s) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact IsRat.add (IsRat.mul ha (e_apply_isRat i s)) (IsRat.mul hb (e_apply_isRat 0 s))

theorem rho0_isRat : IsRat (rho0 k) := by
  unfold rho0
  exact IsRat.sum _ _ (fun s _ => by is_rat)

theorem list0Coeff_isRat (t : Fin k) : IsRat (list0Coeff k t) := by
  unfold list0Coeff
  exact IsRat.ite (IsRat.neg rho0_isRat) (by is_rat)

theorem listJED_isRat (t : Fin k) : IsRat (listJED k t) := by
  unfold listJED
  is_rat

theorem deltaD_isRat (t : Fin k) : IsRat (deltaD k t) := by
  unfold deltaD
  is_rat

omit [NeZero k] in
theorem advCoef_isRat (t : Fin k) : IsRat (advCoef k t) := by
  unfold advCoef
  is_rat

omit [NeZero k] in
theorem delta2_isRat (t : Fin k) : IsRat (delta2 k t) := by
  unfold delta2
  is_rat

/-- Every coordinate of every point of `DD` is rational. -/
theorem DD_isRat (i t s : Fin k) : IsRat (DD i t s) := by
  by_cases hi : i = 0
  · subst hi
    rw [DD_zero, list0Point]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact IsRat.mul (list0Coeff_isRat t) (e_apply_isRat 0 s)
  · rw [DD_of_ne hi, listJD]
    exact axis_combo_isRat _ _ (listJED_isRat t) (deltaD_isRat t) i s

/-- Every coordinate of every point of every adversarial database `DavE j` is rational. -/
theorem DavE_isRat (j i t s : Fin k) : IsRat (DavE j i t s) := by
  by_cases hij : i = j
  · rw [hij, DavE_self, advPointE]
    exact axis_combo_isRat _ _ (advCoef_isRat t) (delta2_isRat t) j s
  · rw [DavE_of_ne hij]
    exact DD_isRat i t s

theorem centroid_isRat (i s : Fin k) : IsRat (centroid i s) := by
  unfold centroid
  split_ifs
  · exact IsRat.zero
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact IsRat.mul (IsRat.ofNat 2) (e_apply_isRat i s)

theorem rhoD_isRat (i : Fin k) : IsRat (rhoD i) := by
  unfold rhoD
  exact IsRat.ite rho0_isRat (by is_rat)

/-- **The price-of-certainty instance is rational.**  For `k ≥ 3`, `DD` is in the
strongest metadata class (distinct points, exact means, exact attained radii, Voronoi
membership), so is every adversarial database `DavE j` (`j ≠ 0`), and all their
coordinates, the centre coordinates and the radii are rational. -/
theorem price_of_certainty_rational (hk : 3 ≤ k) :
    StrongClass k DD ∧ (∀ j : Fin k, j ≠ 0 → StrongClass k (DavE j)) ∧
      (∀ i t s : Fin k, ∃ r : ℚ, (r : ℝ) = DD i t s) ∧
      (∀ j i t s : Fin k, ∃ r : ℚ, (r : ℝ) = DavE j i t s) ∧
      (∀ i s : Fin k, ∃ r : ℚ, (r : ℝ) = centroid i s) ∧
      (∀ i : Fin k, ∃ r : ℚ, (r : ℝ) = rhoD i) :=
  ⟨DD_exact_metadata hk, fun _ hj => DavE_exact_metadata hk hj, DD_isRat, DavE_isRat,
    centroid_isRat, rhoD_isRat⟩

end IndexRecall.Stopping
