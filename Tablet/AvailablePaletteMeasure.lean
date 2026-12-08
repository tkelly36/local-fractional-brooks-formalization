import Tablet.AvailablePalette

open MeasureTheory
open scoped BigOperators

-- [TABLET NODE: AvailablePaletteMeasure]
theorem AvailablePaletteMeasure {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Set V} [Fintype S] [DecidableRel G.Adj]
    (φ : FractionalColoring (G.induce S)) (v : V) :
    NullMeasurableSet (AvailablePalette φ v) volume ∧
    1 - (∑ u ∈ Finset.univ.filter (fun u : S ↦ G.Adj v u.val), volume.real (φ.colors u)) ≤
      volume.real (AvailablePalette φ v) := by
-- BODY
  sorry
