import Tablet.ExactPaletteSubset

open MeasureTheory
open scoped BigOperators

-- [TABLET NODE: SplitPalette]
theorem SplitPalette {ι : Type*} [Fintype ι] {A : Set ℝ}
    (hA : NullMeasurableSet A volume) (hunit : A ⊆ Set.Icc 0 1)
    (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (hsum : ∑ i, m i = volume.real A) :
    ∃ B : ι → Set ℝ, Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ i, B i ⊆ A ∧ NullMeasurableSet (B i) volume ∧ volume.real (B i) = m i) ∧
      volume.real (A \ ⋃ i, B i) = 0 := by
-- BODY
  sorry
