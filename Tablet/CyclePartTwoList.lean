import Tablet.EssentialCycleBounds
import Tablet.AvailablePaletteMeasure

open MeasureTheory
open scoped Classical

-- [TABLET NODE: CyclePartTwoList]
theorem CyclePartTwoList {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) (h3 : (X ∩ P 3).Nonempty)
    {x : V} (hx : x ∈ P 2 ∩ X)
    {S : Set V} (hS : Disjoint S (↑(insert x (X ∩ P 3)) : Set V))
    (φ : FractionalColoring (G.induce S))
    (hφ : ∀ y, volume.real (φ.colors y) = (f.val y.val : ℝ)) :
    (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x) := by
-- BODY
  sorry
