import Tablet.Preamble

open scoped Classical

-- [TABLET NODE: BaseClique]
structure BaseClique {V : Type*} [Fintype V] (G : SimpleGraph V) (K : Finset V) : Prop where
-- BODY
  nonempty : K.Nonempty
  clique : G.IsClique (K : Set V)
  degree_eq : ∀ v ∈ K, G.degree v = G.minDegree
  maximal : ∀ T : Finset V, K ⊆ T → G.IsClique (T : Set V) →
    (∀ v ∈ T, G.degree v = G.minDegree) → T = K
