import Tablet.LostPalettesDisjoint
import Tablet.BaseCliqueOvercoloring
import Tablet.ExistsOptimizedReduction
import Tablet.BaseCliqueIncidences
import Tablet.BaseCliqueThroughVertex

open scoped BigOperators Classical

-- [TABLET NODE: LostColorAverage]
theorem LostColorAverage {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) :
    let (A, U) := BaseCliqueNeighbors G K
    let k : ℚ := K.card
    let a : ℚ := (G.minDegree : ℚ) + 1 / 2
    let ℓ : ℚ := ((G.minDegree + 1 - K.card - A.card : ℕ) : ℚ)
    (ℓ + 1 / 2) / (a + 1) - k / ((a + 1) * a) <
      ∑ u ∈ U,
        let x : ℚ := (K.filter fun v ↦ G.Adj u v).card
        let d : ℚ := G.degree u
        (x * (d + 1 / 2 - k) + k / 2) / (k * (d + 1 / 2) * (d + 1 - x)) := by
-- BODY
  sorry
