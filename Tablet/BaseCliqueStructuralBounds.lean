import Tablet.BaseCliqueIncidences
import Tablet.BaseCliqueSize
import Tablet.DangerousCycleClassification
import Tablet.ExtractDangerousCycleBlowup

open scoped Classical

-- [TABLET NODE: BaseCliqueStructuralBounds]
theorem BaseCliqueStructuralBounds {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K)
    (hℓpos : 0 < G.minDegree + 1 - K.card - (BaseCliqueNeighbors G K).1.card)
    (hδ : 3 ≤ G.minDegree) :
    let (A, U) := BaseCliqueNeighbors G K
    let ℓ := G.minDegree + 1 - K.card - A.card
    2 ≤ ℓ ∧ 2 * ℓ ≤ G.minDegree + 1 ∧
      ∀ u ∈ U, (K.filter (fun v ↦ G.Adj u v)).card ≤ ℓ := by
-- BODY
  sorry
