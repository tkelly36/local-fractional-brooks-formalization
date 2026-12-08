import Tablet.PaletteCellPartition
import Tablet.ExactPaletteSubset

open MeasureTheory
open scoped BigOperators

-- [TABLET NODE: MeasurableHall]
theorem MeasurableHall {V : Type*} [Fintype V] (L : V → Set ℝ)
    (hL : ∀ v, NullMeasurableSet (L v) volume) (hunit : ∀ v, L v ⊆ Set.Icc 0 1)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hhall : ∀ S : Finset V, (∑ v ∈ S, g v) ≤ volume.real (⋃ v ∈ S, L v)) :
    ∃ P : V → Set ℝ, Pairwise (fun v w ↦ Disjoint (P v) (P w)) ∧
      ∀ v, P v ⊆ L v ∧ NullMeasurableSet (P v) volume ∧ volume.real (P v) = g v := by
-- BODY
  sorry
