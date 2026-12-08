import Tablet.NoSimplicialVertex

open scoped Classical

-- [TABLET NODE: TightBrooksCounterexample]
theorem TightBrooksCounterexample {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) :
    ∃ g : Demand V, (∀ v, g.val v = 1 / ((G.degree v : ℚ) + 1 / 2)) ∧
      MinimumBrooksCounterexample G g := by
-- BODY
  sorry
