import Tablet.EssentialCycleRestriction
import Tablet.MinimumNeighborDegree
import Tablet.NoSimplicialVertex

open scoped Classical

-- [TABLET NODE: EssentialCycleBounds]
theorem EssentialCycleBounds {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) {P : Fin 5 → Finset V}
    (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) :
    let T := P 2 ∪ P 3 ∪ P 4
    let δ := G.minDegree
    δ + 1 ≤ T.card ∧ T.card ≤ 2 * δ + 1 ∧ T.card ≤ 2 * X.card ∧
    (P 0).card + (P 2).card ≤ δ ∧ G.degree u ≤ 2 * δ ∧ G.degree w ≤ 2 * δ ∧
    (∀ x ∈ T, x ∉ X → (G.degree x : ℚ) <
      ((T.card : ℚ) + 1 / 2) / (3 / 2 - (X.card : ℚ) / ((T.card : ℚ) - 1 / 2)) - 1 / 2) ∧
    (u ∈ X → (P 0).card = (P 2).card ∧ ∀ x ∈ P 2, ¬ G.Adj u x) ∧
    (Disjoint X (P 3) → 2 * (P 0).card = δ ∧ 2 * (P 2).card = δ) := by
-- BODY
  sorry
