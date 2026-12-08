import Tablet.MeasurableHall
import Tablet.ExactPaletteSubset

open MeasureTheory

-- [TABLET NODE: ThreeVertexListExtension]
theorem ThreeVertexListExtension (L : Fin 3 → Set ℝ) (hm : ∀ i, NullMeasurableSet (L i) volume)
    (hu : ∀ i, L i ⊆ Set.Icc 0 1) (a : ℝ) (ha : 0 ≤ a)
    (h0 : 3 * a / 2 ≤ volume.real (L 0)) (h1 : 5 * a / 2 ≤ volume.real (L 1))
    (h2 : 3 * a / 2 ≤ volume.real (L 2)) :
    ∃ P : Fin 3 → Set ℝ, Disjoint (P 0) (P 1) ∧ Disjoint (P 1) (P 2) ∧
      ∀ i, P i ⊆ L i ∧ NullMeasurableSet (P i) volume ∧ volume.real (P i) = a := by
-- BODY
  sorry
