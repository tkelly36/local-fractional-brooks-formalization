import Tablet.EssentialCycleRestriction

open scoped Classical

-- [TABLET NODE: Turtle]
structure Turtle {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Demand V)
    (P : Fin 5 → Finset V) : Prop where
-- BODY
  blowup : DangerousCycleBlowup G f P
  min_degree : G.minDegree = 2
  restriction : ∃ (v u w : V) (X : Finset V), EssentialCycleRestriction G P v u w X ∧
    X.card = 2 ∧ G.degree u = 4 ∧ G.degree w = 4 ∧
    ∀ x ∈ ({u, w} : Finset V), ∃ y ∉ P 0 ∪ P 1, G.Adj x y ∧ G.degree y = 2
