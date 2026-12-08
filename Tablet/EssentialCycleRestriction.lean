import Tablet.DangerousCycleBlowup

open scoped Classical

-- [TABLET NODE: EssentialCycleRestriction]
structure EssentialCycleRestriction {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : Fin 5 → Finset V) (v u w : V) (X : Finset V) : Prop where
-- BODY
  part_one : P 1 = {v}
  part_four : P 4 = {u}
  part_two : w ∈ P 2
  nonadj : ¬ G.Adj u w
  low : X = (P 2 ∪ P 3 ∪ P 4).filter (fun x ↦ G.degree x = (P 2 ∪ P 3 ∪ P 4).card - 1)
