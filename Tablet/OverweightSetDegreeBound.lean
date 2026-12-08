import Tablet.AdmissibleBrooksDemand

open scoped BigOperators Classical

-- [TABLET NODE: OverweightSetDegreeBound]
theorem OverweightSetDegreeBound {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : AdmissibleBrooksDemand G f) (X Y : Finset V) (hYX : Y ⊆ X)
    (hmass : 1 < ∑ v ∈ X, f.val v) (hY : ∀ v ∈ Y, X.card - 1 ≤ G.degree v)
    (hX : ∀ v ∈ X, v ∉ Y → X.card ≤ G.degree v)
    (u : V) (hu : u ∈ X) (huY : u ∉ Y) :
    (G.degree u : ℚ) < ((X.card : ℚ) + 1 / 2) /
      (3 / 2 - (Y.card : ℚ) / ((X.card : ℚ) - 1 / 2)) - 1 / 2 := by
-- BODY
  sorry
