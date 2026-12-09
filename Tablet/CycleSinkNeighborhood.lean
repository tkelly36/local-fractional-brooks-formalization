import Tablet.CycleBlowupInternalNeighbors
import Tablet.EssentialCycleRestriction

open scoped Classical

-- [TABLET NODE: CycleSinkNeighborhood]
theorem CycleSinkNeighborhood {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) :
    let T := P 2 ∪ P 3 ∪ P 4
    ∀ a ∈ X ∩ P 3, G.neighborFinset a = T.erase a ∧
      ∀ b, G.Adj a b → T.card - 1 ≤ G.degree b := by
-- BODY
  intro T a ha
  obtain ⟨haX, ha3⟩ := Finset.mem_inter.mp ha
  rw [he.low] at haX
  obtain ⟨haT, hdeg⟩ := Finset.mem_filter.mp haX
  have nb : T.erase a = G.neighborFinset a := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨ne, hb⟩ := Finset.mem_erase.mp hb
      apply (G.mem_neighborFinset _ _).mpr
      rcases Finset.mem_union.mp hb with h23 | h4
      · exact hP.consecutive 2 (Finset.mem_union_right _ ha3) h23 ne.symm
      · exact hP.consecutive 3 (Finset.mem_union_left _ ha3) (Finset.mem_union_right _ h4) ne.symm
    · rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_erase_of_mem haT]
  refine ⟨nb.symm, fun b ab ↦ ?_⟩
  have hb := (G.mem_neighborFinset _ _).mpr ab
  rw [← nb] at hb
  have near := (CycleBlowupInternalNeighbors hP b (Finset.mem_erase.mp hb).2).trans
    (Finset.card_le_card Finset.inter_subset_left)
  simpa only [G.card_neighborFinset_eq_degree] using near
