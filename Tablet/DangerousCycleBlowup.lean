import Tablet.Demand

open scoped BigOperators Classical

-- [TABLET NODE: DangerousCycleBlowup]
structure DangerousCycleBlowup {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Demand V)
    (P : Fin 5 → Finset V) : Prop where
-- BODY
  disjoint : Pairwise (fun i j ↦ Disjoint (P i) (P j))
  consecutive : ∀ i, G.IsClique (↑(P i ∪ P (i + 1)) : Set V)
  min_vertices : ∀ v ∈ P 0 ∪ P 1, G.degree v = G.minDegree
  higher_vertices : ∀ v ∈ P 2 ∪ P 4, G.minDegree + 1 ≤ G.degree v
  singleton_one : (P 1).card = 1
  singleton_four : (P 4).card = 1
  size_two : (P 2).card ≤ (P 0).card
  overweight : 1 < ∑ v ∈ P 2 ∪ P 3 ∪ P 4, f.val v
