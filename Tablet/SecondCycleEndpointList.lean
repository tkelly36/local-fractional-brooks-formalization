import Tablet.EssentialCycleBounds
import Tablet.SmallLowDegreePalette
import Tablet.AvailablePaletteMeasure
import Tablet.Turtle

open MeasureTheory
open scoped Classical

-- [TABLET NODE: SecondCycleEndpointList]
theorem SecondCycleEndpointList {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) (hnot : ¬ Turtle G f P)
    {x y : V} (hxy : (x = u ∧ y = w) ∨ (x = w ∧ y = u))
    (horder : (x = u ∧ u ∈ X ∧ w ∉ X) ∨ (u ∉ X ∧ w ∉ X ∧
      ((2 ≤ (P 2).card ∧ x = w) ∨ ((P 2).card = 1 ∧ G.degree x ≤ G.degree y ∧
        (G.degree x = G.degree y →
         ((G.neighborFinset x).filter (fun z ↦ G.degree z = G.minDegree)).card ≤
         ((G.neighborFinset y).filter (fun z ↦ G.degree z = G.minDegree)).card)))))
    (φ : FractionalColoring (G.induce (↑(insert x X) : Set V)ᶜ))
    (hφ : ∀ z, volume.real (φ.colors z) = (f.val z.val : ℝ)) :
    (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x) := by
-- BODY
  sorry
