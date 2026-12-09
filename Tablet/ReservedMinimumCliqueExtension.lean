import Tablet.AvailablePaletteMeasure
import Tablet.MeasurableHall
import Tablet.GlueFractionalColoring
import Tablet.Demand

open MeasureTheory
open scoped Classical

-- [TABLET NODE: ReservedMinimumCliqueExtension]
theorem ReservedMinimumCliqueExtension {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (ht : ∀ a, f.val a = 1 / ((G.degree a : ℚ) + 1 / 2))
    {S : Set V} (φ : FractionalColoring (G.induce S))
    (hφ : ∀ v, volume.real (φ.colors v) = (f.val v.val : ℝ))
    (J : Finset V) (hcl : G.IsClique (J : Set V)) (hd : ∀ a ∈ J, G.degree a = G.minDegree)
    (hdis : ∀ a ∈ J, a ∉ S)
    {x z : V} (hx : x ∉ S) (hxJ : x ∉ J) (hz : z ∈ J) (hadj : G.Adj z x)
    {C : Set ℝ} (hm : NullMeasurableSet C volume) (hunit : C ⊆ Set.Icc 0 1)
    (hc : volume.real C ≤ (1 / 2 : ℝ) / (G.minDegree + 1 / 2 : ℝ)) :
    ∃ θ : FractionalColoring (G.induce (S ∪ (J : Set V))),
      (∀ v, volume.real (θ.colors v) = (f.val v.val : ℝ)) ∧
      (∀ v : S, θ.colors ⟨v.val, Or.inl v.property⟩ = φ.colors v) ∧
      ∀ v : J, Disjoint (θ.colors ⟨v.val, Or.inr v.property⟩) C := by
-- BODY
  classical
  let d : ℝ := G.minDegree + 1 / 2
  have dp : 0 < d := by dsimp [d]; positivity
  have finiteMass {A : Set ℝ} (ha : A ⊆ Set.Icc 0 1) : volume A ≠ ⊤ :=
    measure_ne_top_of_subset ha (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let L (a : J) := AvailablePalette φ a.val \ C
  have Lunit (a : J) : L a ⊆ Set.Icc 0 1 := Set.sdiff_subset.trans Set.sdiff_subset
  have Lmeas (a : J) : NullMeasurableSet (L a) volume := (AvailablePaletteMeasure φ a.val).1.diff hm
  have hall (K : Finset J) : (∑ _a ∈ K, 1 / d) ≤ volume.real (⋃ a ∈ K, L a) := by
    as_aux_lemma =>
      rcases K.eq_empty_or_nonempty with rfl | hK
      · simp
      obtain ⟨a, ha, hsize⟩ : ∃ a ∈ K,
          K.card ≤ J.card - 1 ∨ (K.card = J.card ∧ a.val = z) := by
        by_cases e : K = Finset.univ
        · exact ⟨⟨z, hz⟩, e ▸ Finset.mem_univ _, Or.inr ⟨by simp [e], rfl⟩⟩
        · obtain ⟨a, ha⟩ := hK
          have hk := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr e)
          simp only [Finset.card_univ, Fintype.card_coe] at hk
          exact ⟨a, ha, Or.inl (by omega)⟩
      let N := Finset.univ.filter (fun b : S ↦ G.Adj a.val b.val)
      let M := N.map (Function.Embedding.subtype (· ∈ S))
      have info {b : V} (hb : b ∈ M) : G.Adj a.val b ∧ b ∈ S := by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hb
        exact ⟨(Finset.mem_filter.mp ht).2, t.property⟩
      let F := M ∪ J.erase a.val
      have sub : F ⊆ G.neighborFinset a.val := by
        intro b hb
        apply (G.mem_neighborFinset _ _).mpr
        rcases Finset.mem_union.mp hb with hb | hb
        · exact (info hb).1
        · exact hcl a.property (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm
      have count : F.card = N.card + (J.card - 1) := by
        have dis : Disjoint M (J.erase a.val) := Finset.disjoint_left.mpr fun b hb hb' ↦
          hdis b (Finset.mem_erase.mp hb').2 (info hb).2
        dsimp only [F]
        rw [Finset.card_union_of_disjoint dis, Finset.card_erase_of_mem a.property]
        simp [M]
      have budget : N.card + K.card ≤ G.minDegree := by
        rcases hsize with hk | ⟨hk, eq⟩
        · have hb := Finset.card_le_card sub
          rw [G.card_neighborFinset_eq_degree, hd _ a.property, count] at hb
          omega
        · have hxF : x ∉ F := by
            intro mem
            rcases Finset.mem_union.mp mem with hm | hj
            · exact hx (info hm).2
            · exact hxJ (Finset.mem_erase.mp hj).2
          have hb := Finset.card_le_card (Finset.insert_subset
            ((G.mem_neighborFinset _ _).mpr (eq ▸ hadj)) sub)
          rw [G.card_neighborFinset_eq_degree, hd _ a.property, Finset.card_insert_of_notMem hxF,
            count] at hb
          omega
      have oldMass : N.sum (fun b ↦ volume.real (φ.colors b)) ≤ N.card / d := by
        calc
          _ ≤ N.sum (fun _ ↦ 1 / d) := by
            apply Finset.sum_le_sum
            intro b _
            rw [hφ, ht]
            push_cast
            have hb : (G.minDegree : ℝ) ≤ G.degree b.val := by exact_mod_cast G.minDegree_le_degree b.val
            exact one_div_le_one_div_of_le dp (add_le_add hb le_rfl)
          _ = _ := by simp [div_eq_mul_inv]
      have listMass := (AvailablePaletteMeasure φ a.val).2
      change 1 - N.sum _ ≤ _ at listMass
      have splitMass := measureReal_inter_add_sdiff₀ (s := AvailablePalette φ a.val) hm
        (finiteMass Set.sdiff_subset)
      have interMass := measureReal_mono (μ := volume)
        (Set.inter_subset_right : AvailablePalette φ a.val ∩ C ⊆ C) (finiteMass hunit)
      have lower : (K.card : ℝ) / d ≤ volume.real (L a) := by
        have b : (N.card : ℝ) + K.card ≤ G.minDegree := by exact_mod_cast budget
        have ar : ((N.card : ℝ) + K.card + 1/2) / d ≤ 1 :=
          (div_le_one dp).mpr (add_le_add b le_rfl)
        rw [add_div, add_div] at ar
        change volume.real C ≤ (1/2) / d at hc
        dsimp only [L]
        linarith only [ar, hc, oldMass, listMass, interMass, splitMass]
      have subL : L a ⊆ ⋃ b ∈ K, L b := Set.subset_iUnion_of_subset a (Set.subset_iUnion_of_subset ha le_rfl)
      have upper := measureReal_mono (μ := volume) subL
        (finiteMass (Set.iUnion_subset fun b ↦ Set.iUnion_subset fun _ ↦ Lunit b))
      simpa [div_eq_mul_inv] using lower.trans upper
  obtain ⟨Q, hpair, hQ⟩ := MeasurableHall L Lmeas Lunit (fun _ ↦ 1 / d)
    (fun _ ↦ by positivity) hall
  let D := S ∪ (J : Set V)
  let T : Set D := {v | v.val ∈ S}
  let old (v : T) : S := ⟨v.val.val, v.property⟩
  let back (v : S) : T := ⟨⟨v.val, Or.inl v.property⟩, v.property⟩
  let fresh (v : (Tᶜ : Set D)) : J := ⟨v.val.val, v.val.property.resolve_left v.property⟩
  let φ₀ : FractionalColoring ((G.induce D).induce T) :=
    { colors := fun v ↦ φ.colors (old v)
      in_unit := fun v ↦ φ.in_unit (old v)
      measurable := fun v ↦ φ.measurable (old v)
      adj_disjoint := fun {a b} hab ↦ φ.adj_disjoint (u := old a) (v := old b) hab }
  have same (v : D) : AvailablePalette φ₀ v = AvailablePalette φ v.val := by
    unfold AvailablePalette
    congr 1
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun z ↦ Set.subset_iUnion_of_subset (old z) fun _ hz ↦ hz
    · exact Set.iUnion_subset fun z ↦ Set.subset_iUnion_of_subset (back z) fun _ hz ↦ hz
  let ψ : FractionalColoring ((G.induce D).induce Tᶜ) :=
    { colors := fun v ↦ Q (fresh v)
      in_unit := fun v ↦ (hQ _).1.trans (Lunit _)
      measurable := fun v ↦ (hQ _).2.1
      adj_disjoint := fun {a b} hab ↦ hpair (fun eq : fresh a = fresh b ↦
        (show G.Adj a.val.val b.val.val from hab).ne (congrArg (fun t : J ↦ t.val) eq)) }
  obtain ⟨θ, ho, hn⟩ := GlueFractionalColoring φ₀ ψ (fun v ↦ by
    rw [same]; exact (hQ (fresh v)).1.trans Set.sdiff_subset)
  refine ⟨θ, ?_, fun v ↦ ho (back v), ?_⟩
  · intro v
    by_cases hv : v ∈ T
    · rw [ho ⟨v, hv⟩]; exact hφ (old ⟨v, hv⟩)
    · rw [hn ⟨v, hv⟩, ht, hd _ (fresh ⟨v, hv⟩).property]
      push_cast
      exact (hQ (fresh ⟨v, hv⟩)).2.2
  · intro v
    rw [hn ⟨⟨v.val, Or.inr v.property⟩, hdis _ v.property⟩]
    exact Set.disjoint_left.mpr fun _ hb ↦ ((hQ v).1 hb).2
