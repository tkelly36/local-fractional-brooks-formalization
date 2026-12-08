import Tablet.EssentialCycleBounds
import Tablet.TrimFractionalColoring
import Tablet.AvailablePalette

open MeasureTheory
open scoped Classical

-- [TABLET NODE: CycleCommonPalette]
theorem CycleCommonPalette {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) {P : Fin 5 → Finset V}
    (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) :
    ∃ φ : FractionalColoring (G.induce (↑(P 0 ∪ X ∪ {v, u, w}) : Set V)ᶜ),
      (∀ x, volume.real (φ.colors x) = (f.val x.val : ℝ)) ∧
      (1 / 2 : ℝ) / max
        ((G.degree u : ℝ) + G.degree w - (P 2 ∪ P 3 ∪ P 4).card + 1 / 2)
        ((G.minDegree : ℝ) + 1 / 2) ≤
        volume.real (AvailablePalette φ u ∩ AvailablePalette φ w) := by
-- BODY
  sorry
