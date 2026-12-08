import Tablet.Demand

open scoped BigOperators Classical

-- [TABLET NODE: AdmissibleBrooksDemand]
noncomputable def AdmissibleBrooksDemand {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : Demand V) : Prop :=
-- BODY
  (∀ v, f.val v ≤ 1 / ((G.degree v : ℚ) + 1 / 2)) ∧
    (∀ K : Finset V, G.IsClique (K : Set V) → (∑ v ∈ K, f.val v) ≤ 1)
