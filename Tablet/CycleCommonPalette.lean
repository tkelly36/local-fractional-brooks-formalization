import Tablet.EssentialCycleBounds
import Tablet.IdentifiedEndpointPalette

open MeasureTheory
open scoped Classical

-- [TABLET NODE: CycleCommonPalette]
theorem CycleCommonPalette {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) {P : Fin 5 → Finset V}
    (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) :
    ∃ φ : FractionalColoring (G.induce (↑(P 0 ∪ X ∪ {v, u, w}) : Set V)ᶜ),
      (∀ x, volume.real (φ.colors x) = (f.val x.val : ℝ)) ∧
      (1 / 2 : ℝ) / max
        ((G.degree u : ℝ) + G.degree w - (P 2 ∪ P 3 ∪ P 4).card + 1 / 2)
        ((G.minDegree : ℝ) + 1 / 2) ≤
        volume.real (AvailablePalette φ u ∩ AvailablePalette φ w) := by
-- BODY
  classical
  let T := P 2 ∪ P 3 ∪ P 4
  let S := (↑(P 0 ∪ X ∪ {v, u, w}) : Set V)ᶜ
  let : Fintype S := Fintype.ofFinite S
  let N (x : V) := Finset.univ.filter (fun y : S ↦ G.Adj x y.val)
  let M := max ((G.degree u : ℚ) + G.degree w - 2 * X.card + 1/2)
    ((G.minDegree : ℚ) + 1/2)
  obtain ⟨_, hup, hhalf, _, _, _, _, hequal, _⟩ := EssentialCycleBounds h hP he
  change T.card ≤ 2 * G.minDegree + 1 at hup
  change T.card ≤ 2 * X.card at hhalf
  have low (x : V) (hx : x ∈ X) : x ∈ T ∧ G.degree x = T.card - 1 := by
    rw [he.low] at hx
    exact Finset.mem_filter.mp hx
  have apart {i j : Fin 5} (hij : i ≠ j) {x : V} (hi : x ∈ P i) : x ∉ P j :=
    Finset.disjoint_left.mp (hP.disjoint hij) hi
  have hv : v ∈ P 1 := by simp [he.part_one]
  have hu : u ∈ P 4 := by simp [he.part_four]
  have hw := he.part_two
  have hne : u ≠ w := fun eq ↦ apart (by decide : (4 : Fin 5) ≠ 2) hu (eq ▸ hw)
  have edge (i : Fin 5) {x y : V} (hx : x ∈ P i) (hy : y ∈ P (i+1)) : G.Adj x y := by
    apply hP.consecutive i (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
    rintro rfl
    exact apart (by fin_cases i <;> decide) hx hy
  have subU : P 0 ∪ P 3 ⊆ G.neighborFinset u := by
    intro y hy
    apply (G.mem_neighborFinset _ _).mpr
    rcases Finset.mem_union.mp hy with h0 | h3
    · exact edge 4 hu h0
    · exact (edge 3 h3 hu).symm
  have subW : insert v ((P 2 ∪ P 3).erase w) ⊆ G.neighborFinset w := by
    intro y hy
    apply (G.mem_neighborFinset _ _).mpr
    rcases Finset.mem_insert.mp hy with rfl | hym
    · exact (edge 1 hv hw).symm
    obtain ⟨hne', hym⟩ := Finset.mem_erase.mp hym
    exact hP.consecutive 2 (Finset.mem_union_left _ hw) hym hne'.symm
  have hv23 : v ∉ P 2 ∪ P 3 := Finset.notMem_union.mpr
    ⟨apart (by decide) hv, apart (by decide) hv⟩
  have avoids (y : S) : y.val ∉ P 0 ∧ y.val ∉ X ∧ y.val ≠ v := by
    have hy := y.property
    change y.val ∉ P 0 ∪ X ∪ {v, u, w} at hy
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
    exact ⟨fun hy0 ↦ hy (Or.inl (Or.inl hy0)), fun hyX ↦ hy (Or.inl (Or.inr hyX)),
      fun hyv ↦ hy (Or.inr (Or.inl hyv))⟩
  have hM : ((Finset.univ.filter (fun x : S ↦ G.Adj u x.val ∨ G.Adj w x.val)).card : ℚ)
      + 1/2 ≤ M := by
    rw [Finset.filter_or]
    change ((N u ∪ N w).card : ℚ) + 1/2 ≤ M
    by_cases both : u ∈ X ∧ w ∈ X
    · -- The forced neighbors already exhaust both degrees.
      have c23 := Finset.card_union_of_disjoint (hP.disjoint (by decide : (2 : Fin 5) ≠ 3))
      have tcard : T.card = (P 2 ∪ P 3).card + 1 := by
        dsimp only [T]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hP.disjoint (by decide), hP.disjoint (by decide)⟩), hP.singleton_four]
      have eqU : P 0 ∪ P 3 = G.neighborFinset u := by
        apply Finset.eq_of_subset_of_card_le subU
        rw [G.card_neighborFinset_eq_degree, (low _ both.1).2, tcard, c23,
          Finset.card_union_of_disjoint (hP.disjoint (by decide)), (hequal both.1).1]
        omega
      have eqW : insert v ((P 2 ∪ P 3).erase w) = G.neighborFinset w := by
        apply Finset.eq_of_subset_of_card_le subW
        rw [G.card_neighborFinset_eq_degree, (low _ both.2).2, tcard,
          Finset.card_insert_of_notMem (fun hv' ↦ hv23 (Finset.mem_of_mem_erase hv')),
          Finset.card_erase_of_mem (Finset.mem_union_left _ hw)]
        have := Finset.card_pos.mpr (⟨w, Finset.mem_union_left (P 3) hw⟩ :
          (P 2 ∪ P 3).Nonempty)
        omega
      have ct : (N u ∪ N w).card ≤ (T \ X).card := by
        apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
        intro y hy
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ?_, (avoids y).2.1⟩
        rcases Finset.mem_union.mp hy with hy | hy
        · have hy' := (G.mem_neighborFinset u y.val).mpr (Finset.mem_filter.mp hy).2
          rw [← eqU] at hy'
          exact Finset.mem_union_right _ ((Finset.mem_union.mp hy').resolve_left (avoids y).1)
        · have hy' := (G.mem_neighborFinset w y.val).mpr (Finset.mem_filter.mp hy).2
          rw [← eqW] at hy'
          exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp hy').resolve_left (avoids y).2.2)
      have cs := Finset.card_sdiff_add_card_eq_card (show X ⊆ T from fun x hx ↦ (low x hx).1)
      apply le_trans _ (le_max_right _ _)
      exact add_le_add (Nat.cast_le.mpr (show (N u ∪ N w).card ≤ G.minDegree by omega)) le_rfl
    · -- Count disjoint surviving and deleted neighbors before casting the bounds.
      have count (x : V) (D : Finset V) (hD : D ⊆ G.neighborFinset x)
          (del : ∀ y : S, y.val ∉ D) : (N x).card + D.card ≤ G.degree x := by
        let e := Function.Embedding.subtype (· ∈ S)
        have dis : Disjoint ((N x).map e) D := by
          refine Finset.disjoint_left.mpr ?_
          intro y hy
          obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
          exact del z
        have sub : (N x).map e ∪ D ⊆ G.neighborFinset x := by
          intro y hy
          rcases Finset.mem_union.mp hy with hy | hy
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
            exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hz).2
          · exact hD hy
        simpa only [Finset.card_union_of_disjoint dis, Finset.card_map,
          G.card_neighborFinset_eq_degree] using Finset.card_le_card sub
      let A := X ∩ P 2
      let B := X ∩ P 3
      let J := X ∩ (P 2 ∪ P 3)
      have jc : J.card = A.card + B.card := by
        change (X ∩ (P 2 ∪ P 3)).card = _
        rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
        exact (hP.disjoint (by decide : (2 : Fin 5) ≠ 3)).mono
          Finset.inter_subset_right Finset.inter_subset_right
      have splitX {x : V} (hx : x ∈ X) : x ∈ J ∨ x = u := by
        rcases Finset.mem_union.mp (low x hx).1 with h23 | h4
        · exact Or.inl (Finset.mem_inter.mpr ⟨hx, h23⟩)
        · exact Or.inr (by simpa only [he.part_four, Finset.mem_singleton] using h4)
      have ucount : (N u).card + ((P 0).card + B.card) ≤ G.degree u := by
        have c := count u (P 0 ∪ B)
          ((Finset.union_subset_union_right (show B ⊆ P 3 from Finset.inter_subset_right)).trans subU)
          (fun y hy ↦ (Finset.mem_union.mp hy).elim (avoids y).1
            (fun hb ↦ (avoids y).2.1 (Finset.mem_inter.mp hb).1))
        rwa [Finset.card_union_of_disjoint ((hP.disjoint (by decide : (0 : Fin 5) ≠ 3)).mono_right
          (show B ⊆ P 3 from Finset.inter_subset_right))] at c
      have wcount : (N w).card + ((J.erase w).card + 1) ≤ G.degree w := by
        have sub : insert v (J.erase w) ⊆ insert v ((P 2 ∪ P 3).erase w) :=
          Finset.insert_subset_insert _ (Finset.erase_subset_erase _ Finset.inter_subset_right)
        have c := count w _ (sub.trans subW) (fun y hy ↦ (Finset.mem_insert.mp hy).elim
          (avoids y).2.2 (fun hj ↦ (avoids y).2.1 (Finset.mem_inter.mp (Finset.mem_of_mem_erase hj)).1))
        rwa [Finset.card_insert_of_notMem (fun hj ↦ hv23
          (Finset.mem_inter.mp (Finset.mem_of_mem_erase hj)).2)] at c
      have a2 : A.card ≤ (P 2).card := Finset.card_le_card Finset.inter_subset_right
      have size := hP.size_two
      have enough : X.card ≤ (P 0).card + B.card ∧ X.card ≤ (J.erase w).card + 1 := by
        by_cases huX : u ∈ X
        · have hwX : w ∉ X := fun hwX ↦ both ⟨huX, hwX⟩
          have cx : X.card ≤ J.card + 1 := (Finset.card_le_card
            (show X ⊆ insert u J from fun _ hx ↦ Finset.mem_insert.mpr (splitX hx).symm)).trans
              (Finset.card_insert_le ..)
          have a' : A ⊆ (P 2).erase w := by
            intro x hx
            exact Finset.mem_erase.mpr ⟨fun eq ↦ hwX (eq ▸ (Finset.mem_inter.mp hx).1),
              (Finset.mem_inter.mp hx).2⟩
          have ca := Finset.card_le_card a'
          have c2 := Finset.card_erase_add_one hw
          have hwJ : w ∉ J := fun hj ↦ hwX (Finset.mem_inter.mp hj).1
          rw [Finset.erase_eq_of_notMem hwJ]
          omega
        · have cx := Finset.card_le_card (show X ⊆ J from fun _ hx ↦
            (splitX hx).resolve_right (fun eq ↦ huX (eq ▸ hx)))
          have cj : J.card - 1 ≤ (J.erase w).card := Finset.pred_card_le_card_erase
          omega
      have unionBound := Finset.card_union_le (N u) (N w)
      have c : ((N u ∪ N w).card : ℚ) + 2 * (X.card : ℚ) ≤ (G.degree u : ℚ) + G.degree w := by
        exact_mod_cast (show (N u ∪ N w).card + 2 * X.card ≤ G.degree u + G.degree w by omega)
      exact le_trans (by linarith only [c]) (le_max_left _ _)
  obtain ⟨φ, hφ, C, _, hC, mass⟩ :=
    IdentifiedEndpointPalette h S u w hne he.nonadj (by simp [S]) (by simp [S]) M hM
  refine ⟨φ, hφ, ?_⟩
  have fin : volume (AvailablePalette φ u ∩ AvailablePalette φ w) ≠ ⊤ :=
    measure_ne_top_of_subset (Set.inter_subset_left.trans
      (Set.sdiff_subset : AvailablePalette φ u ⊆ Set.Icc 0 1))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have mono := measureReal_mono hC fin
  rw [mass] at mono
  apply le_trans _ mono
  have posM : 0 < (M : ℝ) := by
    have pos : 0 < M := lt_of_lt_of_le (by positivity) hM
    exact_mod_cast pos
  apply div_le_div_of_nonneg_left (by norm_num) posM
  dsimp only [M]
  push_cast
  apply max_le_max _ le_rfl
  have hr : (T.card : ℝ) ≤ 2 * (X.card : ℝ) := by exact_mod_cast hhalf
  change _ ≤ (G.degree u : ℝ) + G.degree w - T.card + 1/2
  linarith only [hr]
