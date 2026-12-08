import Tablet.BaseCliqueThroughVertex
import Tablet.MinimumNeighborCount

open scoped Classical

-- [TABLET NODE: BaseCliqueSize]
theorem BaseCliqueSize {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) {K : Finset V} (hK : BaseClique G K) :
    ((G.minDegree : ℚ) + 1 / 2) / 2 < (K.card : ℚ) ∧ G.minDegree + 1 ≤ 2 * K.card := by
-- BODY
  sorry
