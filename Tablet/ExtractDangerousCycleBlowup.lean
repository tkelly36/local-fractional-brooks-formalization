import Tablet.DangerousCycleBlowup
import Tablet.BaseCliqueIncidences
import Tablet.BaseCliqueThroughVertex
import Tablet.MeasurableHall

open scoped Classical

-- [TABLET NODE: ExtractDangerousCycleBlowup]
theorem ExtractDangerousCycleBlowup {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) {v u : V} (hv : v ∈ K) (hn : ¬ G.Adj u v) :
    let (A, U) := BaseCliqueNeighbors G K
    let ℓ := G.minDegree + 1 - K.card - A.card
    let Q := K.filter fun w ↦ G.Adj u w
    u ∈ U → ℓ ≤ Q.card →
    ∃ P : Fin 5 → Finset V, DangerousCycleBlowup G f P ∧ P 0 = Q ∧ P 1 = {v} ∧
      (P 2).Nonempty ∧ P 2 ⊆ U.filter (fun w ↦ G.Adj v w) ∧ P 4 = {u} := by
-- BODY
  sorry
