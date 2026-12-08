import Tablet.AdmissibleBrooksDemand

open scoped Classical

-- [TABLET NODE: InducedAdmissibleBrooksDemand]
theorem InducedAdmissibleBrooksDemand {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : AdmissibleBrooksDemand G f) (S : Set V) :
    AdmissibleBrooksDemand (G.induce S) (⟨fun v : S ↦ f.val v.val, fun v ↦ f.property v.val⟩) := by
-- BODY
  sorry
