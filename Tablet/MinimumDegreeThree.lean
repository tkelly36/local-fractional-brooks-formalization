import Tablet.DegreeTwoInTurtle

open scoped Classical

-- [TABLET NODE: MinimumDegreeThree]
theorem MinimumDegreeThree {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2)) :
    3 ≤ G.minDegree := by
-- BODY
  sorry
