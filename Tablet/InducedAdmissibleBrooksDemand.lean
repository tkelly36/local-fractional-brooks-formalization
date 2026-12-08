import Tablet.AdmissibleBrooksDemand

open scoped Classical

-- [TABLET NODE: InducedAdmissibleBrooksDemand]
theorem InducedAdmissibleBrooksDemand {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : AdmissibleBrooksDemand G f) (S : Set V) :
    AdmissibleBrooksDemand (G.induce S) (⟨fun v : S ↦ f.val v.val, fun v ↦ f.property v.val⟩) := by
-- BODY
  constructor
  · intro v
    have hdeg : (G.induce S).degree v ≤ G.degree v.val :=
      (SimpleGraph.Copy.induce G S).degree_le v
    have hdegQ : ((G.induce S).degree v : ℚ) ≤ (G.degree v.val : ℚ) :=
      Nat.cast_le.mpr hdeg
    exact (h.1 v.val).trans (one_div_le_one_div_of_le
      (by positivity)
      (add_le_add hdegQ le_rfl))
  · intro K hK
    let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
    have hclique : G.IsClique (K.map e : Set V) := by
      rw [Finset.coe_map]
      exact SimpleGraph.isClique_induce_iff.mp hK
    simpa only [Finset.sum_map, e, Function.Embedding.subtype_apply] using
      h.2 (K.map e) hclique
