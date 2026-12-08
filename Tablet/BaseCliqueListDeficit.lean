import Tablet.BaseCliqueThroughVertex
import Tablet.MeasurableHall

open MeasureTheory
open scoped Classical

-- [TABLET NODE: BaseCliqueListDeficit]
theorem BaseCliqueListDeficit {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) (φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hφ : ∀ u, volume.real (φ.colors u) = (f.val u.val : ℝ)) :
    (∀ v ∈ K, ((K.card : ℝ) + 1 / 2) / ((G.minDegree : ℝ) + 3 / 2) ≤
      volume.real (AvailablePalette φ v)) ∧
    volume.real (⋃ v ∈ (K : Set V), AvailablePalette φ v) <
      (K.card : ℝ) / ((G.minDegree : ℝ) + 1 / 2) := by
-- BODY
  classical
  let S : Set V := (K : Set V)ᶜ
  let N (v : V) := Finset.univ.filter (fun u : S ↦ G.Adj v u.val)
  let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have hcount (v : V) (hv : v ∈ K) :
      (N v).card + K.card = G.minDegree + 1 := by
    have hd : Disjoint ((N v).map e) (K.erase v) := by
      apply Finset.disjoint_left.mpr
      intro u hu hK'
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hu
      exact w.property (Finset.mem_erase.mp hK').2
    have heq : (N v).map e ∪ K.erase v = G.neighborFinset v := by
      ext u
      rw [Finset.mem_union, G.mem_neighborFinset]
      constructor
      · rintro (hu | hu)
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
          exact (Finset.mem_filter.mp hw).2
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hu
          exact hK.clique hv hmem hne.symm
      · intro hadj
        by_cases hu : u ∈ K
        · exact Or.inr (Finset.mem_erase.mpr ⟨hadj.ne.symm, hu⟩)
        · exact Or.inl (Finset.mem_map.mpr ⟨⟨u, hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint hd, Finset.card_map,
      G.card_neighborFinset_eq_degree, hK.degree_eq v hv] at hc
    have he := Finset.card_erase_add_one hv
    omega
  have hf (v : V) : (f.val v : ℝ) = 1 / ((G.degree v : ℝ) + 1 / 2) := by
    rw [ht]
    push_cast
    rfl
  have hden : 0 < (G.minDegree : ℝ) + 3 / 2 := by positivity
  have hbase : 0 < (G.minDegree : ℝ) + 1 / 2 := by positivity
  have hlist (v : V) (hv : v ∈ K) :
      ((K.card : ℝ) + 1 / 2) / ((G.minDegree : ℝ) + 3 / 2) ≤
        volume.real (AvailablePalette φ v) := by
    have hbig (u : S) (hu : u ∈ N v) : G.minDegree + 1 ≤ G.degree u.val := by
      have hadj : G.Adj v u.val := (Finset.mem_filter.mp hu).2
      have hne : G.degree u.val ≠ G.minDegree := by
        intro he
        have hcanon := (BaseCliqueThroughVertex h (hK.degree_eq v hv)).2 K hK hv
        apply u.property
        change u.val ∈ K
        rw [hcanon]
        exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hadj, he⟩)
      have := G.minDegree_le_degree u.val
      omega
    have hsum : (N v).sum (fun u ↦ volume.real (φ.colors u)) ≤
        (N v).card * (1 / ((G.minDegree : ℝ) + 3 / 2)) := by
      apply (Finset.sum_le_card_nsmul (N v) _ _ ?_).trans_eq (nsmul_eq_mul ..)
      intro u hu
      rw [hφ, hf]
      apply one_div_le_one_div_of_le hden
      have hdeg : (G.minDegree : ℝ) + 1 ≤ (G.degree u.val : ℝ) := by exact_mod_cast hbig u hu
      linarith only [hdeg]
    have hc : ((N v).card : ℝ) + K.card = (G.minDegree : ℝ) + 1 := by exact_mod_cast hcount v hv
    calc
      _ = 1 - (N v).card * (1 / ((G.minDegree : ℝ) + 3 / 2)) := by
        rw [mul_one_div, eq_sub_iff_add_eq, ← add_div, div_eq_iff hden.ne']
        linarith only [hc]
      _ ≤ 1 - (N v).sum (fun u ↦ volume.real (φ.colors u)) := sub_le_sub_left hsum _
      _ ≤ _ := (AvailablePaletteMeasure φ v).2
  refine ⟨hlist, ?_⟩
  by_contra! hfull
  apply h.uncolorable
  let L (v : K) := AvailablePalette φ v.val
  have hunit (v : K) : L v ⊆ Set.Icc 0 1 := fun _ hx ↦ hx.1
  have hall (T : Finset K) : (T.card : ℝ) / ((G.minDegree : ℝ) + 1 / 2) ≤
      volume.real (⋃ v ∈ T, L v) := by
    by_cases ht0 : T = ∅
    · simp [ht0]
    by_cases htall : T = Finset.univ
    · have hU : (⋃ v ∈ T, L v) = ⋃ v ∈ (K : Set V), AvailablePalette φ v := by
        ext x
        simp only [htall, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Subtype.exists,
          Finset.mem_coe, L]
      rw [hU, htall, Finset.card_univ, Fintype.card_coe]
      exact hfull
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr ht0
    have htcard : T.card + 1 ≤ K.card := by
      simpa only [Fintype.card_coe] using Nat.succ_le_of_lt (T.card_lt_iff_ne_univ.mpr htall)
    have hsmall : (T.card : ℝ) + 1 ≤ K.card := by exact_mod_cast htcard
    have hkNat : K.card ≤ G.minDegree + 1 := by have := hcount v v.property; omega
    have hk : (K.card : ℝ) ≤ (G.minDegree : ℝ) + 1 := by exact_mod_cast hkNat
    have hfin : volume (⋃ w ∈ T, L w) ≠ ⊤ := measure_ne_top_of_subset
      (Set.iUnion_subset fun w ↦ Set.iUnion_subset fun _ ↦ hunit w)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    calc
      _ ≤ ((K.card : ℝ) - 1 / 2) / ((G.minDegree : ℝ) + 1 / 2) :=
        div_le_div_of_nonneg_right (by linarith only [hsmall]) hbase.le
      _ ≤ ((K.card : ℝ) + 1 / 2) / ((G.minDegree : ℝ) + 3 / 2) := by
        apply (div_le_div_iff₀ hbase hden).mpr
        nlinarith only [hk]
      _ ≤ volume.real (L v) := hlist v v.property
      _ ≤ _ := measureReal_mono (Set.subset_iUnion₂_of_subset v hv (by rfl)) hfin
  obtain ⟨P, hdis, hP⟩ := MeasurableHall L (fun v ↦ (AvailablePaletteMeasure φ v.val).1) hunit
    (fun _ ↦ 1 / ((G.minDegree : ℝ) + 1 / 2)) (fun _ ↦ (one_div_pos.mpr hbase).le)
    (fun T ↦ by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one_div] using hall T)
  let idx (v : (Sᶜ : Set V)) : K := ⟨v.val, not_not.mp v.property⟩
  let ψ : FractionalColoring (G.induce Sᶜ) :=
    { colors := fun v ↦ P (idx v)
      in_unit := fun v ↦ (hP _).1.trans (hunit (idx v))
      measurable := fun v ↦ (hP (idx v)).2.1
      adj_disjoint := fun {u v} huv ↦ hdis (fun he : idx u = idx v ↦
        huv.ne (Subtype.ext (congrArg (fun w : K ↦ w.val) he))) }
  obtain ⟨θ, hS, hc⟩ := GlueFractionalColoring φ ψ (fun v ↦ (hP (idx v)).1)
  refine ⟨θ, fun v ↦ ?_⟩
  by_cases hv : v ∈ S
  · rw [hS ⟨v, hv⟩, hφ]
  · rw [hc ⟨v, hv⟩]
    change (f.val v : ℝ) ≤ volume.real (P (idx ⟨v, hv⟩))
    rw [(hP _).2.2, hf, hK.degree_eq v (not_not.mp hv)]
