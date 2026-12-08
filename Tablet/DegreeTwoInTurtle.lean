import Tablet.BaseCliqueOutsidePositive
import Tablet.DangerousCycleClassification
import Tablet.ExtractDangerousCycleBlowup
import Tablet.GlueColoringsOnClique

open scoped Classical

-- [TABLET NODE: DegreeTwoInTurtle]
theorem DegreeTwoInTurtle {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {v : V} (hv : G.degree v = 2) :
    ∃ P : Fin 5 → Finset V, Turtle G f P ∧ v ∈ P 0 ∪ P 1 := by
-- BODY
  sorry
