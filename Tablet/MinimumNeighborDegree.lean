import Tablet.OverweightSetDegreeBound
import Tablet.ClosedNeighborhoodDemand

open scoped Classical

-- [TABLET NODE: MinimumNeighborDegree]
theorem MinimumNeighborDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) (v u : V)
    (hv : G.degree v = G.minDegree) (hu : G.Adj v u) :
    G.degree u ≤ 2 * G.degree v ∧
    (G.degree v < G.degree u →
      (G.degree u : ℚ) < ((G.degree v : ℚ) + 3 / 2) /
        (3 / 2 - (((insert v (G.neighborFinset v)).filter
          (fun w ↦ G.degree w = G.degree v)).card : ℚ) / ((G.degree v : ℚ) + 1 / 2)) - 1 / 2) := by
-- BODY
  sorry
