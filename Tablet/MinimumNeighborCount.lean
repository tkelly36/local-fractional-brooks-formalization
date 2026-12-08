import Tablet.ClosedNeighborhoodDemand

open scoped Classical

-- [TABLET NODE: MinimumNeighborCount]
theorem MinimumNeighborCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) (v : V) (hv : G.degree v = G.minDegree) :
    (((G.neighborFinset v).filter (fun u ↦ G.degree v < G.degree u)).card : ℚ) <
      ((G.degree v : ℚ) + 3 / 2) / 2 := by
-- BODY
  sorry
