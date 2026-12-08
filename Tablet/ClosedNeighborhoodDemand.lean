import Tablet.MinimumBrooksCounterexample
import Tablet.InducedAdmissibleBrooksDemand
import Tablet.TrimFractionalColoring
import Tablet.AvailablePaletteMeasure
import Tablet.GlueFractionalColoring

open scoped BigOperators Classical

-- [TABLET NODE: ClosedNeighborhoodDemand]
theorem ClosedNeighborhoodDemand {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) (v : V) :
    1 < f.val v + ∑ u ∈ G.neighborFinset v, f.val u := by
-- BODY
  sorry
