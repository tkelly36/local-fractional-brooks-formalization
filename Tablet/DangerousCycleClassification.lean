import Tablet.CycleCommonPalette
import Tablet.CyclePartTwoList
import Tablet.FirstCycleEndpointList
import Tablet.SecondCycleEndpointList
import Tablet.SinkCliqueOverlap
import Tablet.SkewTurtle

open scoped Classical

-- [TABLET NODE: DangerousCycleClassification]
theorem DangerousCycleClassification {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) :
    2 * (P 0).card = G.minDegree ∧ 2 * (P 2).card = G.minDegree ∧
    (G.minDegree = 2 → Turtle G f P ∨ SkewTurtle G f P) := by
-- BODY
  sorry
