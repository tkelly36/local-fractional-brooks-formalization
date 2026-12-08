import Tablet.BaseCliqueThroughVertex
import Tablet.BaseCliqueNeighbors

open scoped BigOperators Classical

-- [TABLET NODE: BaseCliqueIncidences]
theorem BaseCliqueIncidences {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) {K : Finset V} (hK : BaseClique G K) :
    let (A, U) := BaseCliqueNeighbors G K
    let δ := G.minDegree
    let ℓ := δ + 1 - K.card - A.card
    K.card + A.card ≤ δ + 1 ∧
      (∀ u ∈ A ∪ U, δ + 1 ≤ G.degree u) ∧
      (∀ v ∈ K, (U.filter fun u ↦ G.Adj v u).card = ℓ) ∧
      (∀ u ∈ U, 1 ≤ (K.filter fun v ↦ G.Adj u v).card ∧
        (K.filter fun v ↦ G.Adj u v).card ≤ K.card - 1) ∧
      (∑ u ∈ U, (K.filter fun v ↦ G.Adj u v).card) = ℓ * K.card := by
-- BODY
  sorry
