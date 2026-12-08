import Tablet.EssentialCycleBounds
import Tablet.SmallLowDegreePalette
import Tablet.AvailablePaletteMeasure

open MeasureTheory
open scoped Classical

-- [TABLET NODE: FirstCycleEndpointList]
theorem FirstCycleEndpointList {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X)
    (φ : FractionalColoring (G.induce (↑(P 0 ∪ X ∪ {v, u, w}) : Set V)ᶜ))
    (hφ : ∀ x, volume.real (φ.colors x) = (f.val x.val : ℝ))
    {x : V} (hx : x = u ∨ x = w) :
    (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x) := by
-- BODY
  sorry
