import Tablet.Preamble

open scoped Classical

-- [TABLET NODE: BaseCliqueNeighbors]
noncomputable def BaseCliqueNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    (K : Finset V) : Finset V × Finset V :=
-- BODY
  (Finset.univ.filter (fun u ↦ u ∉ K ∧ ∀ v ∈ K, G.Adj u v),
   Finset.univ.filter (fun u ↦ u ∉ K ∧ (∃ v ∈ K, G.Adj u v) ∧ ∃ w ∈ K, ¬ G.Adj u w))
