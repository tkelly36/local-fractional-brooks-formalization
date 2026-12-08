import Tablet.BaseClique
import Tablet.AvailablePaletteMeasure
import Tablet.GlueFractionalColoring
import Tablet.InducedAdmissibleBrooksDemand
import Tablet.MinimumBrooksCounterexample
import Tablet.ThreeVertexListExtension
import Tablet.TrimFractionalColoring

open scoped Classical

-- [TABLET NODE: BaseCliqueThroughVertex]
theorem BaseCliqueThroughVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) {v : V} (hv : G.degree v = G.minDegree) :
    let K := insert v ((G.neighborFinset v).filter (fun u ↦ G.degree u = G.minDegree))
    BaseClique G K ∧ ∀ T : Finset V, BaseClique G T → v ∈ T → T = K := by
-- BODY
  sorry
