import Tablet.DangerousCycleBlowup

open scoped Classical

-- [TABLET NODE: CycleBlowupInternalNeighbors]
theorem CycleBlowupInternalNeighbors {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) :
    let T := P 2 ∪ P 3 ∪ P 4
    let B := P 0 ∪ P 1 ∪ T
    ∀ y ∈ T, T.card - 1 ≤ (G.neighborFinset y ∩ B).card := by
-- BODY
  intro T B y hy
  have pair (i j : Fin 5) (hne : i ≠ j) :
      (P i ∪ P j).card = (P i).card + (P j).card :=
    Finset.card_union_of_disjoint (hP.disjoint hne)
  have size : T.card = (P 2 ∪ P 3).card + 1 := by
    change (P 2 ∪ P 3 ∪ P 4).card = _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hP.disjoint (by decide), hP.disjoint (by decide)⟩), hP.singleton_four]
  have tB : T ⊆ B := Finset.subset_union_right
  rcases Finset.mem_union.mp hy with hy23 | hy4
  · rcases Finset.mem_union.mp hy23 with hy2 | hy3
    · let A := P 1 ∪ (P 2 ∪ P 3)
      have yA : y ∈ A := Finset.mem_union_right _ hy23
      have sub : A.erase y ⊆ G.neighborFinset y ∩ B := by
        intro z hz
        obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
        rcases Finset.mem_union.mp hz with hz1 | hz23
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            (hP.consecutive 1 (Finset.mem_union_right _ hy2)
              (Finset.mem_union_left _ hz1) hne.symm),
            Finset.mem_union_left _ (Finset.mem_union_right _ hz1)⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            (hP.consecutive 2 hy23 hz23 hne.symm), tB (Finset.mem_union_left _ hz23)⟩
      have cardA : A.card = 1 + (P 2 ∪ P 3).card := by
        change (P 1 ∪ (P 2 ∪ P 3)).card = _
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
          ⟨hP.disjoint (by decide), hP.disjoint (by decide)⟩), hP.singleton_one]
      have bound := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem yA, cardA] at bound
      omega
    · have sub : T.erase y ⊆ G.neighborFinset y ∩ B := by
        intro z hz
        obtain ⟨hne, hzT⟩ := Finset.mem_erase.mp hz
        refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_, tB hzT⟩
        rcases Finset.mem_union.mp hzT with hz23 | hz4
        · exact hP.consecutive 2 hy23 hz23 hne.symm
        · exact hP.consecutive 3 (Finset.mem_union_left _ hy3)
            (Finset.mem_union_right _ hz4) hne.symm
      simpa only [Finset.card_erase_of_mem hy] using Finset.card_le_card sub
  · have sub : P 0 ∪ P 3 ⊆ G.neighborFinset y ∩ B := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz0 | hz3
      · have ne := fun e : y = z ↦ Finset.disjoint_left.mp
          (hP.disjoint (by decide : (4 : Fin 5) ≠ 0)) (e ▸ hy4) hz0
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
          (hP.consecutive 4 (Finset.mem_union_left _ hy4) (Finset.mem_union_right _ hz0) ne),
          Finset.mem_union_left _ (Finset.mem_union_left _ hz0)⟩
      · have ne := fun e : y = z ↦ Finset.disjoint_left.mp
          (hP.disjoint (by decide : (4 : Fin 5) ≠ 3)) (e ▸ hy4) hz3
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
          (hP.consecutive 3 (Finset.mem_union_right _ hy4) (Finset.mem_union_left _ hz3) ne),
          tB (Finset.mem_union_left _ (Finset.mem_union_right _ hz3))⟩
    have bound := Finset.card_le_card sub
    rw [pair 0 3 (by decide)] at bound
    rw [size, pair 2 3 (by decide)]
    have := hP.size_two
    omega
