import Tablet.SwitchablePalette
import Tablet.BaseCliqueListDeficit
import Tablet.BaseCliqueThroughVertex
import Tablet.MinimumNeighborDegree

open MeasureTheory
open scoped Classical

-- [TABLET NODE: SwitchablePalettePositive]
theorem SwitchablePalettePositive {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) (φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hφ : ∀ u, volume.real (φ.colors u) = (f.val u.val : ℝ))
    (u : ((K : Set V)ᶜ : Set V)) {v : V} (hv : v ∈ K) (huv : G.Adj v u.val) :
    0 < volume.real (SwitchablePalette φ u v) := by
-- BODY
  classical
  let S : Set V := (K : Set V)ᶜ
  let N := Finset.univ.filter (fun w : S ↦ G.Adj v w.val)
  let A := φ.colors u
  let W := ⋃ w ∈ N.erase u, φ.colors w
  let L := AvailablePalette φ v
  let U := ⋃ w ∈ (K : Set V), AvailablePalette φ w
  let r := volume.real (A ∩ W)
  let d : ℝ := G.minDegree
  have huN : u ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hseen : (⋃ w ∈ N, φ.colors w) = A ∪ W := by
    calc
      _ = ⋃ w ∈ insert u (N.erase u), φ.colors w := by rw [Finset.insert_erase huN]
      _ = _ := Finset.set_biUnion_insert _ _ _
  have hL : L = Set.Icc 0 1 \ (A ∪ W) := by
    rw [← hseen]
    simp only [L, AvailablePalette, N, Finset.mem_filter, Finset.mem_univ, true_and, S]
  have hswitch : SwitchablePalette φ u v = A \ (U ∪ W) := by
    simp only [SwitchablePalette, A, U, W, N, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, S]
  have hfin {T : Set ℝ} (hT : T ⊆ Set.Icc 0 1) : volume T ≠ ⊤ :=
    measure_ne_top_of_subset hT (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hAunit : A ⊆ Set.Icc 0 1 := φ.in_unit u
  have hWunit : W ⊆ Set.Icc 0 1 :=
    Set.iUnion_subset fun w ↦ Set.iUnion_subset fun _ ↦ φ.in_unit w
  have hWm : NullMeasurableSet W volume :=
    NullMeasurableSet.iUnion fun w ↦ NullMeasurableSet.iUnion fun _ ↦ φ.measurable w
  have hUm : NullMeasurableSet U volume := NullMeasurableSet.iUnion fun w ↦
    NullMeasurableSet.iUnion fun _ ↦ (AvailablePaletteMeasure φ w).1
  have hUunit : U ⊆ Set.Icc 0 1 := Set.iUnion_subset fun w ↦
    Set.iUnion_subset fun _ ↦ (show AvailablePalette φ w ⊆ _ from fun _ hx ↦ hx.1)
  have hcount : N.card + K.card = G.minDegree + 1 := by
    let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
    have hd : Disjoint (N.map e) (K.erase v) := by
      apply Finset.disjoint_left.mpr
      intro w hw hwK
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hw
      exact z.property (Finset.mem_erase.mp hwK).2
    have heq : N.map e ∪ K.erase v = G.neighborFinset v := by
      ext w
      rw [Finset.mem_union, G.mem_neighborFinset]
      constructor
      · rintro (hw | hw)
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
          exact (Finset.mem_filter.mp hz).2
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
          exact hK.clique hv hmem hne.symm
      · intro hw
        by_cases hwK : w ∈ K
        · exact Or.inr (Finset.mem_erase.mpr ⟨hw.ne.symm, hwK⟩)
        · exact Or.inl (Finset.mem_map.mpr ⟨⟨w, hwK⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint hd, Finset.card_map,
      G.card_neighborFinset_eq_degree, hK.degree_eq v hv] at hc
    have he := Finset.card_erase_add_one hv
    omega
  have hf (w : V) : (f.val w : ℝ) = 1 / ((G.degree w : ℝ) + 1 / 2) := by
    rw [ht]
    push_cast
    rfl
  have hden : 0 < d + 3 / 2 := by dsimp [d]; positivity
  have hbase : 0 < d + 1 / 2 := by dsimp [d]; positivity
  have hsum : N.sum (fun w ↦ volume.real (φ.colors w)) ≤ N.card * (1 / (d + 3 / 2)) := by
    apply (Finset.sum_le_card_nsmul N _ _ ?_).trans_eq (nsmul_eq_mul ..)
    intro w hw
    have hne : G.degree w.val ≠ G.minDegree := by
      intro he
      have hcanon := (BaseCliqueThroughVertex h (hK.degree_eq v hv)).2 K hK hv
      apply w.property
      change w.val ∈ K
      rw [hcanon]
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset v _).mpr (Finset.mem_filter.mp hw).2, he⟩)
    have hdeg : G.minDegree + 1 ≤ G.degree w.val :=
      lt_of_le_of_ne (G.minDegree_le_degree _) hne.symm
    have hreal : d + 1 ≤ (G.degree w.val : ℝ) := by dsimp [d]; exact_mod_cast hdeg
    rw [hφ, hf]
    apply one_div_le_one_div_of_le hden
    linarith only [hreal]
  -- The palette union counts A ∩ W only once, unlike the neighbor sum.
  have hseenMass : volume.real (A ∪ W) + r ≤ N.sum (fun w ↦ volume.real (φ.colors w)) := by
    calc
      _ = volume.real A + volume.real W := measureReal_union_add_inter₀ hWm
        (hfin hAunit) (hfin hWunit)
      _ ≤ volume.real A + _ := add_le_add_right (measureReal_biUnion_finset_le
        (μ := volume) (N.erase u) φ.colors) _
      _ = _ := Finset.add_sum_erase N (fun w ↦ volume.real (φ.colors w)) huN
  have hlist : ((K.card : ℝ) - 1 / 2) / (d + 1 / 2) + r ≤ volume.real L := by
    have hc : (N.card : ℝ) + K.card = d + 1 := by dsimp only [d]; exact_mod_cast hcount
    have hk : (K.card : ℝ) ≤ d + 1 := by linarith only [hc, Nat.cast_nonneg (α := ℝ) N.card]
    have hfrac : ((K.card : ℝ) - 1 / 2) / (d + 1 / 2) ≤
        ((K.card : ℝ) + 1 / 2) / (d + 3 / 2) := by
      apply (div_le_div_iff₀ hbase hden).mpr
      nlinarith only [hk]
    have hrat : ((K.card : ℝ) + 1 / 2) / (d + 3 / 2) =
        1 - N.card * (1 / (d + 3 / 2)) := by
      rw [mul_one_div, eq_sub_iff_add_eq, ← add_div, div_eq_iff hden.ne']
      linarith only [hc]
    have hsplit := measureReal_inter_add_sdiff₀ ((φ.measurable u).union hWm)
      (hfin (Set.Subset.rfl (s := Set.Icc (0 : ℝ) 1)))
    rw [Set.inter_eq_right.mpr (Set.union_subset hAunit hWunit), ← hL,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero] at hsplit
    linarith only [hfrac, hrat, hseenMass.trans hsum, hsplit]
  -- Split the full list union into L and the part outside L.
  let Z := U \ L
  have hLU : L ⊆ U := Set.subset_iUnion₂_of_subset v hv (by rfl)
  have hparts : volume.real L + volume.real Z = volume.real U := by
    have hLm : NullMeasurableSet L volume := (AvailablePaletteMeasure φ v).1
    simpa only [Set.inter_eq_right.mpr hLU, Z] using
      (measureReal_inter_add_sdiff₀ hLm (hfin hUunit))
  have hdef : volume.real U < (K.card : ℝ) / (d + 1 / 2) :=
    (BaseCliqueListDeficit h ht hK φ hφ).2
  have hbudget : r + volume.real Z < (1 / 2) / (d + 1 / 2) := by
    rw [sub_div] at hlist
    linarith only [hlist, hparts, hdef]
  have hremoved : A ∩ (U ∪ W) ⊆ Z ∪ (A ∩ W) := by
    rintro x ⟨hxA, hxU | hxW⟩
    · refine Or.inl ⟨hxU, ?_⟩
      rw [hL]
      exact fun hx ↦ hx.2 (Or.inl hxA)
    · exact Or.inr ⟨hxA, hxW⟩
  have hremovedMass : volume.real (A ∩ (U ∪ W)) < (1 / 2) / (d + 1 / 2) := by
    have hZU : Z ⊆ Set.Icc 0 1 := Set.sdiff_subset.trans hUunit
    have hmono := measureReal_mono hremoved
      (hfin (Set.union_subset hZU (Set.inter_subset_left.trans hAunit)))
    have hle := hmono.trans (measureReal_union_le _ _)
    change _ ≤ volume.real Z + r at hle
    linarith only [hle, hbudget]
  have hmass : (1 / 2) / (d + 1 / 2) < volume.real A := by
    have hdeg := (MinimumNeighborDegree h v u.val (hK.degree_eq v hv) huv).1
    rw [hK.degree_eq v hv] at hdeg
    have hreal : (G.degree u.val : ℝ) ≤ 2 * d := by dsimp only [d]; exact_mod_cast hdeg
    change _ < volume.real (φ.colors u)
    rw [hφ, hf]
    apply (div_lt_div_iff₀ hbase (by positivity)).mpr
    linarith only [hreal]
  have hsplit := measureReal_inter_add_sdiff₀ (hUm.union hWm) (hfin hAunit)
  rw [hswitch]
  linarith only [hsplit, hremovedMass, hmass]
