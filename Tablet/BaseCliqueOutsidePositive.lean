import Tablet.BaseCliqueIncidences
import Tablet.BaseCliqueSize
import Tablet.BaseCliqueThroughVertex
import Tablet.SmallLowDegreePalette
import Tablet.SinkCliqueOverlap
import Tablet.MinimumNeighborDegree

open scoped Classical

-- [TABLET NODE: BaseCliqueOutsidePositive]
theorem BaseCliqueOutsidePositive {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) :
    0 < G.minDegree + 1 - K.card - (BaseCliqueNeighbors G K).1.card := by
-- BODY
  sorry
