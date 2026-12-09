import Tablet.ExtractionPaletteOverlap
import Tablet.TrimFractionalColoring

open MeasureTheory
open scoped Classical

-- [TABLET NODE: ExtractionOverweightClique]
theorem ExtractionOverweightClique {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ y, f.val y = 1 / ((G.degree y : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) {u v : V} (hv : v ∈ K) (hn : ¬ G.Adj u v) :
    let (A, U) := BaseCliqueNeighbors G K
    let Q := K.filter (G.Adj u)
    let X := insert v Q
    let W := U.filter (G.Adj v)
    u ∈ U → G.minDegree + 1 - K.card - A.card ≤ Q.card →
    ∃ R : Finset V, Disjoint R X ∧ (1 < ∑ x ∈ R, f.val x) ∧
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
        G.Adj x y ∨ (x = u ∧ y ∈ W) ∨ (y = u ∧ x ∈ W) := by
-- BODY
  classical
  let A := (BaseCliqueNeighbors G K).1
  let U := (BaseCliqueNeighbors G K).2
  let ℓ := G.minDegree + 1 - K.card - A.card
  let Q := K.filter (G.Adj u)
  let X := insert v Q
  let W := U.filter (G.Adj v)
  change u ∈ U → ℓ ≤ Q.card → ∃ R : Finset V, Disjoint R X ∧ _ ∧ _
  intro hu hcount
  have uK : u ∉ K := (Finset.mem_filter.mp hu).2.1
  have XK : X ⊆ K := Finset.insert_subset hv (Finset.filter_subset ..)
  have uX : u ∉ X := fun hx ↦ uK (XK hx)
  have uW : u ∉ W := fun hw ↦ hn (Finset.mem_filter.mp hw).2.symm
  have vX : v ∈ X := Finset.mem_insert_self ..
  have uniform (x : V) (hx : x ∈ K) : (U.filter (G.Adj x)).card = ℓ :=
    (BaseCliqueIncidences hK).2.1 x hx
  obtain ⟨z, hz⟩ : Q.Nonempty := Finset.card_pos.mp ((BaseCliqueIncidences hK).2.2.1 u hu).1
  let S : Set V := (X : Set V)ᶜ
  let H : SimpleGraph S :=
    { Adj := fun x y ↦ G.Adj x.val y.val ∨ (x.val = u ∧ y.val ∈ W) ∨ (y.val = u ∧ x.val ∈ W)
      symm := by
        constructor
        rintro x y (ha | hb | hc)
        · exact Or.inl ha.symm
        · exact Or.inr (Or.inr hb)
        · exact Or.inr (Or.inl hc)
      loopless := ⟨by
        rintro x (ha | ⟨he, hw⟩ | ⟨he, hw⟩)
        · exact ha.ne rfl
        all_goals exact uW (he ▸ hw)⟩ }
  let : DecidableRel H.Adj := fun _ _ ↦ Classical.propDecidable _
  let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let g : Demand S := ⟨fun y ↦ f.val y.val, fun y ↦ f.property y.val⟩
  have deg (x : S) : H.degree x ≤ G.degree x.val := by
    as_aux_lemma =>
      let N := G.neighborFinset x.val \ X
      let M := (H.neighborFinset x).map e
      have size : M.card = H.degree x := (Finset.card_map ..).trans (H.card_neighborFinset_eq_degree x)
      have info (y : V) (hy : y ∈ M) :
          y ∈ N ∨ (x.val = u ∧ y ∈ W) ∨ (y = u ∧ x.val ∈ W) := by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hy
        rcases (H.mem_neighborFinset _ _).1 ht with ha | ha | ha
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).2 ha, t.property⟩)
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr ha)
      have bound (D : Finset V) (hd : ∀ y ∈ D, G.Adj x.val y ∧ y ∈ X) :
          N.card + D.card ≤ G.degree x.val := by
        have sub : D ⊆ G.neighborFinset x.val ∩ X := fun y hy ↦
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).2 (hd y hy).1, (hd y hy).2⟩
        have hc := Finset.card_sdiff_add_card_inter (G.neighborFinset x.val) X
        rw [G.card_neighborFinset_eq_degree] at hc
        exact (Nat.add_le_add_left (Finset.card_le_card sub) N.card).trans hc.le
      rw [← size]
      by_cases hx : x.val = u
      · have sub : M ⊆ N ∪ W := by
          intro y hy
          rcases info y hy with h | h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ h.2
          · exact (uW (hx ▸ h.2)).elim
        have hb := bound Q (fun y hy ↦ ⟨hx ▸ (Finset.mem_filter.mp hy).2, Finset.mem_insert_of_mem hy⟩)
        have hc : W.card ≤ Q.card := (uniform v hv).le.trans hcount
        exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
          ((Nat.add_le_add_left hc _).trans hb))
      by_cases hw : x.val ∈ W
      · have sub : M ⊆ insert u N := by
          intro y hy
          rcases info y hy with h | h | h
          · exact Finset.mem_insert_of_mem h
          · exact (hx h.1).elim
          · exact Finset.mem_insert.mpr (Or.inl h.1)
        have hb := bound {v} (by
          intro y hy
          obtain rfl := Finset.mem_singleton.mp hy
          exact ⟨(Finset.mem_filter.mp hw).2.symm, vX⟩)
        exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans (by simpa using hb))
      · have sub : M ⊆ N := fun y hy ↦ (info y hy).resolve_right
          (fun hh ↦ hh.elim (fun hh ↦ hx hh.1) (fun hh ↦ hw hh.2))
        exact (Finset.card_le_card sub).trans (by simpa using bound ∅ (by simp))
  have noColor : ¬ ∃ θ : FractionalColoring H, ∀ x, (g.val x : ℝ) ≤ volume.real (θ.colors x) := by
    as_aux_lemma =>
      rintro ⟨θ, hθ⟩
      obtain ⟨ψ, hψ⟩ := TrimFractionalColoring g θ hθ
      let φ : FractionalColoring (G.induce S) :=
        { ψ with adj_disjoint := fun {x y} ha ↦ ψ.adj_disjoint (u := x) (v := y) (Or.inl ha) }
      have exactφ (x : S) : volume.real (φ.colors x) = (f.val x.val : ℝ) := (hψ x).2
      let p (y : V) := if hy : y ∉ X then φ.colors ⟨y, hy⟩ else ∅
      let Z := U.filter (G.Adj z)
      let C := ⋃ y ∈ W, p y
      let C' := ⋃ y ∈ Z, p y
      let a : ℝ := f.val v
      have overlap : ((ℓ : ℝ) - 1/2) * a < volume.real (C ∩ C') :=
        ExtractionPaletteOverlap h ht hK hv hn hu hcount hz φ exactφ
      have uZ : u ∈ Z := Finset.mem_filter.mpr ⟨hu, (Finset.mem_filter.mp hz).2.symm⟩
      have ex (t : ℝ) (hc : t ∈ C) : t ∉ p u := by
        obtain ⟨y, hy, hp⟩ := Set.mem_iUnion₂.mp hc
        have hyX : y ∉ X := fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2.1 (XK h)
        have ha : H.Adj ⟨u, uX⟩ ⟨y, hyX⟩ := Or.inr (Or.inl ⟨rfl, hy⟩)
        simp only [p, dif_pos hyX] at hp
        simpa only [p, dif_pos uX] using
          (fun hu' ↦ Set.disjoint_left.mp (ψ.adj_disjoint ha) hu' hp : t ∉ φ.colors ⟨u, uX⟩)
      have sub : C ∩ C' ⊆ ⋃ y ∈ Z.erase u, p y := by
        intro t ht
        obtain ⟨y, hy, hp⟩ := Set.mem_iUnion₂.mp ht.2
        have ne : y ≠ u := fun e ↦ ex t ht.1 (e ▸ hp)
        exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_erase.mpr ⟨ne, hy⟩, hp⟩
      have cap (y : V) : (f.val y : ℝ) ≤ a := by
        apply Rat.cast_le.mpr
        rw [ht y, ht v, hK.degree_eq v hv]
        exact one_div_le_one_div_of_le (by positivity)
          (add_le_add (Nat.cast_le.mpr (G.minDegree_le_degree y)) le_rfl)
      have pu (y : V) : p y ⊆ Set.Icc 0 1 := by
        dsimp only [p]; split <;> first | exact φ.in_unit _ | exact Set.empty_subset _
      have finiteMass : volume (⋃ y ∈ Z.erase u, p y) ≠ ⊤ := measure_ne_top_of_subset
        (Set.iUnion_subset fun y ↦ Set.iUnion_subset fun _ ↦ pu y)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      have upper : volume.real (C ∩ C') ≤ (Z.erase u).card * a := by
        apply ((measureReal_mono sub finiteMass).trans (measureReal_biUnion_finset_le ..)).trans
        apply (Finset.sum_le_card_nsmul _ _ a ?_).trans_eq (nsmul_eq_mul ..)
        intro y hy
        have hyX : y ∉ X := fun hm ↦
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).1).2.1 (XK hm)
        simpa only [p, dif_pos hyX, exactφ] using cap y
      have countZ := Finset.card_erase_add_one uZ
      rw [show Z.card = ℓ from uniform z (Finset.mem_filter.mp hz).1] at countZ
      have cr : ((Z.erase u).card : ℝ) + 1 = ℓ := by exact_mod_cast countZ
      have ha : 0 ≤ a := Rat.cast_nonneg.mpr (f.property v).1
      nlinarith only [upper, overlap, congrArg (· * a) cr, ha]
  have bad : ¬ AdmissibleBrooksDemand H g := fun ha ↦ noColor
    (h.smaller (Fintype.card_subtype_lt (p := fun y ↦ y ∈ S) (x := v) (by exact fun hv ↦ hv vX)) H g ha)
  have vertex (x : S) : g.val x ≤ 1 / ((H.degree x : ℚ) + 1/2) := by
    apply (h.admissible.1 x.val).trans
    exact one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr (deg x)) le_rfl)
  obtain ⟨R, hR, heavy⟩ : ∃ R : Finset S, H.IsClique (R : Set S) ∧ 1 < ∑ x ∈ R, g.val x := by
    by_contra! hall
    exact bad ⟨vertex, hall⟩
  refine ⟨R.map e, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hy
    exact x.property
  · rw [Finset.sum_map]
    exact heavy
  · intro x hx y hy hxy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hy
    exact hR hs ht (fun eq ↦ hxy (congrArg e eq))
