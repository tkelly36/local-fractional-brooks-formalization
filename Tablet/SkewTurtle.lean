import Tablet.EssentialCycleRestriction

open scoped Classical

-- [TABLET NODE: SkewTurtle]
structure SkewTurtle {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Demand V)
    (P : Fin 5 → Finset V) : Prop where
-- BODY
  blowup : DangerousCycleBlowup G f P
  min_degree : G.minDegree = 2
  restriction : ∃ (v u w : V) (X : Finset V), EssentialCycleRestriction G P v u w X ∧
    X.card = 2 ∧ G.degree u = 3 ∧ G.degree w = 3
