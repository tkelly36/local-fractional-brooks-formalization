import Tablet.CycleBlowupInternalNeighbors
import Tablet.EssentialCycleRestriction
import Tablet.SinkCliqueOverlap

open MeasureTheory
open scoped Classical

-- [TABLET NODE: CycleSinkReserveBound]
theorem CycleSinkReserveBound {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X)
    (hu : u ∉ X ∩ P 3) (hw : w ∉ X ∩ P 3)
    (ψ : FractionalColoring (G.induce (↑(X ∩ P 3) : Set V)ᶜ))
    (hψ : ∀ a, volume.real (ψ.colors a) = (f.val a.val : ℝ))
    {C : Set ℝ} (_hm : NullMeasurableSet C volume) (hc : C ⊆ ψ.colors ⟨u, hu⟩ ∩ ψ.colors ⟨w, hw⟩) :
    volume.real C < (1 / 2 : ℝ) / max
      ((G.degree u : ℝ) + G.degree w - (P 2 ∪ P 3 ∪ P 4).card + 1 / 2)
      ((G.minDegree : ℝ) + 1 / 2) := by
-- BODY
  classical
  let T := P 2 ∪ P 3 ∪ P 4
  let K := X ∩ P 3
  let S := (↑(insert u (insert w K)) : Set V)ᶜ
  let D := (K : Set V)ᶜ
  let old (a : S) : D :=
    ⟨a.val, fun ha ↦ a.property (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))⟩
  let φ : FractionalColoring (G.induce S) :=
    { colors := fun a ↦ ψ.colors (old a)
      in_unit := fun a ↦ ψ.in_unit (old a)
      measurable := fun a ↦ ψ.measurable (old a)
      adj_disjoint := fun {a b} ab ↦ ψ.adj_disjoint (u := old a) (v := old b) ab }
  have inheritList (e : D) : ψ.colors e ⊆ AvailablePalette φ e.val := by
    intro p hp
    refine ⟨ψ.in_unit e hp, ?_⟩
    intro hin
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hin
    obtain ⟨adj, hb⟩ := Set.mem_iUnion.mp hb
    exact Set.disjoint_left.mp (ψ.adj_disjoint (u := e) (v := old b) adj) hp hb
  have finiteMass {A : Set ℝ} (ha : A ⊆ Set.Icc 0 1) : volume A ≠ ⊤ :=
    measure_ne_top_of_subset ha (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have listMass (e : D) : (f.val e.val : ℝ) ≤ volume.real (AvailablePalette φ e.val) := by
    rw [← hψ e]
    exact measureReal_mono (inheritList e) (finiteMass Set.sdiff_subset)
  have hu4 : u ∈ P 4 := by simp [he.part_four]
  have nePart {i j : Fin 5} (ij : i ≠ j) {a b : V} (ha : a ∈ P i) (hb : b ∈ P j) : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp (hP.disjoint ij) ha hb
  have ck : G.IsClique (K : Set V) := fun a ha b hb ne ↦
    hP.consecutive 3 (Finset.mem_union_left _ (Finset.mem_inter.mp ha).2)
      (Finset.mem_union_left _ (Finset.mem_inter.mp hb).2) ne
  have deg (a : V) (ha : a ∈ K) : G.degree a = T.card - 1 := by
    have hh := (Finset.mem_inter.mp ha).1
    rw [he.low] at hh
    exact (Finset.mem_filter.mp hh).2
  have nb (a : V) (ha : a ∈ K) : T.erase a = G.neighborFinset a := by
    have ha3 := (Finset.mem_inter.mp ha).2
    have haT : a ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ ha3)
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨ne, hb⟩ := Finset.mem_erase.mp hb
      apply (G.mem_neighborFinset _ _).mpr
      rcases Finset.mem_union.mp hb with h23 | h4
      · exact hP.consecutive 2 (Finset.mem_union_right _ ha3) h23 ne.symm
      · exact hP.consecutive 3 (Finset.mem_union_left _ ha3) (Finset.mem_union_right _ h4) ne.symm
    · rw [G.card_neighborFinset_eq_degree, deg a ha, Finset.card_erase_of_mem haT]
  have external (a : V) (ha : a ∈ K) (b : V) (ab : G.Adj a b) (_ : b ∉ K) :
      T.card - 1 ≤ G.degree b := by
    have hb := (G.mem_neighborFinset _ _).mpr ab
    rw [← nb a ha] at hb
    have near := (CycleBlowupInternalNeighbors hP b (Finset.mem_erase.mp hb).2).trans
      (Finset.card_le_card Finset.inter_subset_left)
    simpa only [G.card_neighborFinset_eq_degree] using near
  have adjU (a : V) (ha : a ∈ K) : G.Adj u a :=
    hP.consecutive 3 (Finset.mem_union_right _ hu4) (Finset.mem_union_left _ (Finset.mem_inter.mp ha).2)
      (nePart (by decide : (4 : Fin 5) ≠ 3) hu4 (Finset.mem_inter.mp ha).2)
  have adjW (a : V) (ha : a ∈ K) : G.Adj w a :=
    hP.consecutive 2 (Finset.mem_union_left _ he.part_two) (Finset.mem_union_right _ (Finset.mem_inter.mp ha).2)
      (nePart (by decide : (2 : Fin 5) ≠ 3) he.part_two (Finset.mem_inter.mp ha).2)
  have bound := SinkCliqueOverlap h ht K ck (T.card - 1) deg external u w
    (nePart (by decide : (4 : Fin 5) ≠ 2) hu4 he.part_two) he.nonadj adjU adjW φ
    (fun a ↦ hψ (old a)) (listMass ⟨u, hu⟩) (listMass ⟨w, hw⟩)
  have hT : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, Finset.mem_union_right _ hu4⟩
  rw [Nat.cast_sub hT, Nat.cast_one] at bound
  have eq : (G.degree u : ℝ) + G.degree w - (T.card - 1 : ℝ) - 1/2 =
      G.degree u + G.degree w - (T.card : ℝ) + 1/2 := by ring
  rw [eq] at bound
  exact lt_of_le_of_lt (measureReal_mono (hc.trans (Set.inter_subset_inter
    (inheritList ⟨u, hu⟩) (inheritList ⟨w, hw⟩))) (finiteMass (Set.inter_subset_left.trans Set.sdiff_subset))) bound
