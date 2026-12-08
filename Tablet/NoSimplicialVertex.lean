import Tablet.ClosedNeighborhoodDemand

open scoped Classical

-- [TABLET NODE: NoSimplicialVertex]
theorem NoSimplicialVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) :
    Nonempty V ∧ 2 ≤ G.minDegree ∧
      ∀ v, ¬ G.IsClique (insert v (G.neighborSet v)) := by
-- BODY
  sorry
