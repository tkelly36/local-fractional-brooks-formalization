import Tablet.Preamble

open scoped Classical

-- [TABLET NODE: CouplePaletteTraceMasses]
theorem CouplePaletteTraceMasses {A B K : Type*} [Fintype A] [Fintype B] [DecidableEq K]
    (a : A → ℝ) (b : B → ℝ) (s : A → K) (t : B → K)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hm : ∀ k, (∑ i, if s i = k then a i else 0) = ∑ j, if t j = k then b j else 0) :
    ∃ w : A × B → ℝ, (∀ p, 0 ≤ w p) ∧
      (∀ i, ∑ j, w (i, j) = a i) ∧ (∀ j, ∑ i, w (i, j) = b j) ∧
      ∀ p, w p ≠ 0 → s p.1 = t p.2 ∧ a p.1 ≠ 0 ∧ b p.2 ≠ 0 := by
-- BODY
  classical
  let M (k : K) := ∑ i, if s i = k then a i else 0
  have hM (k : K) : 0 ≤ M k :=
    Finset.sum_nonneg fun i _ ↦ by split <;> first | exact ha i | exact le_rfl
  have leA (i : A) : a i ≤ M (s i) := by
    dsimp only [M]
    rw [← Finset.sum_filter]
    exact Finset.single_le_sum (fun j _ ↦ ha j) (by simp)
  have leB (j : B) : b j ≤ M (t j) := by
    dsimp only [M]
    rw [hm, ← Finset.sum_filter]
    exact Finset.single_le_sum (fun i _ ↦ hb i) (by simp)
  have cancel (x m : ℝ) (hx : 0 ≤ x) (hle : x ≤ m) : x * m / m = x := by
    by_cases h : m = 0
    · subst m
      simp [le_antisymm hle hx]
    · exact mul_div_cancel_right₀ x h
  let w (p : A × B) := if s p.1 = t p.2 then a p.1 * b p.2 / M (s p.1) else 0
  refine ⟨w, fun p ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp only [w]
    split <;> first | exact div_nonneg (mul_nonneg (ha _) (hb _)) (hM _) | exact le_rfl
  · calc
      _ = a i * (∑ j, if t j = s i then b j else 0) / M (s i) := by
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : s i = t j
        · simp [w, e]
        · simp [w, e, Ne.symm e]
      _ = a i := by rw [← hm]; exact cancel _ _ (ha i) (leA i)
  · calc
      _ = b j * (∑ i, if s i = t j then a i else 0) / M (t j) := by
        rw [Finset.mul_sum, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        by_cases e : s i = t j <;> simp [w, e, mul_comm]
      _ = b j := cancel _ _ (hb j) (leB j)
  · by_cases e : s p.1 = t p.2
    · exact ⟨e, fun h ↦ hp (by simp [w, e, h]), fun h ↦ hp (by simp [w, e, h])⟩
    · exact False.elim (hp (by simp [w, e]))
