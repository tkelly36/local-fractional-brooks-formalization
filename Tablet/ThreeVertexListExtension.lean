import Tablet.MeasurableHall
import Tablet.ExactPaletteSubset

open MeasureTheory

-- [TABLET NODE: ThreeVertexListExtension]
theorem ThreeVertexListExtension (L : Fin 3 → Set ℝ) (hm : ∀ i, NullMeasurableSet (L i) volume)
    (hu : ∀ i, L i ⊆ Set.Icc 0 1) (a : ℝ) (ha : 0 ≤ a)
    (h0 : 3 * a / 2 ≤ volume.real (L 0)) (h1 : 5 * a / 2 ≤ volume.real (L 1))
    (h2 : 3 * a / 2 ≤ volume.real (L 2)) :
    ∃ P : Fin 3 → Set ℝ, Disjoint (P 0) (P 1) ∧ Disjoint (P 1) (P 2) ∧
      ∀ i, P i ⊆ L i ∧ NullMeasurableSet (P i) volume ∧ volume.real (P i) = a := by
-- BODY
  classical
  let C := L 0 ∩ L 2
  let r := volume.real C
  have hC : NullMeasurableSet C volume := (hm 0).inter (hm 2)
  have hCu : C ⊆ Set.Icc 0 1 := Set.inter_subset_left.trans (hu 0)
  have hfin {B : Set ℝ} (hB : B ⊆ Set.Icc 0 1) : volume B ≠ ⊤ :=
    measure_ne_top_of_subset hB (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have indices : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  by_cases hlarge : a ≤ r
  · obtain ⟨_, _, B, _, hBC, hmB, hB⟩ := ExactPaletteSubset hC hCu ha hlarge
    have hrem := le_measureReal_sdiff (μ := volume) (s₁ := L 1) (hfin (hBC.trans hCu))
    obtain ⟨_, _, D, _, hDsub, hmD, hD⟩ := ExactPaletteSubset ((hm 1).diff hmB)
      (Set.sdiff_subset.trans (hu 1)) ha (by linarith only [hrem, h1, hB, ha])
    have hd : Disjoint D B := Set.disjoint_left.mpr fun _ hx ↦ (hDsub hx).2
    refine ⟨fun i ↦ if i = 1 then D else B, hd.symm, hd, ?_⟩
    intro i
    rcases indices i with rfl | rfl | rfl
    · exact ⟨hBC.trans Set.inter_subset_left, hmB, hB⟩
    · exact ⟨hDsub.trans Set.sdiff_subset, hmD, hD⟩
    · exact ⟨hBC.trans Set.inter_subset_right, hmB, hB⟩
  · have hr : r < a := lt_of_not_ge hlarge
    let M (i : Fin 3) := L i \ C
    let g (i : Fin 3) := if i = 1 then a else a - r
    have hM (i) : NullMeasurableSet (M i) volume := (hm i).diff hC
    have hMu (i) : M i ⊆ Set.Icc 0 1 := Set.sdiff_subset.trans (hu i)
    have hg (i) : 0 ≤ g i := by
      dsimp [g]
      split <;> first | exact ha | exact sub_nonneg.mpr hr.le
    have hrem (i) : volume.real (L i) - r ≤ volume.real (M i) :=
      le_measureReal_sdiff (hfin hCu)
    have hdis : Disjoint (M 0) (M 2) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 ⟨hx.1, hy.1⟩
    have hends : 3 * a - 2 * r ≤ volume.real (M 0 ∪ M 2) := by
      rw [measureReal_union₀ (hM 2) hdis.aedisjoint (hfin (hMu 0)) (hfin (hMu 2))]
      linarith only [h0, h2, hrem 0, hrem 2]
    have hall (S : Finset (Fin 3)) : ∑ i ∈ S, g i ≤ volume.real (⋃ i ∈ S, M i) := by
      let U := ⋃ i ∈ S, M i
      have hU : volume U ≠ ⊤ :=
        hfin (Set.iUnion_subset fun i ↦ Set.iUnion_subset fun _ ↦ hMu i)
      have inc {i} (hi : i ∈ S) : M i ⊆ U :=
        fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩
      have one {i} (hi : i ∈ S) : volume.real (M i) ≤ volume.real U :=
        measureReal_mono (inc hi) hU
      have both (hl : 0 ∈ S) (hr' : 2 ∈ S) : 3 * a - 2 * r ≤ volume.real U :=
        hends.trans (measureReal_mono (Set.union_subset (inc hl) (inc hr')) hU)
      have hs : (∑ i ∈ S, g i) = ∑ i : Fin 3, if i ∈ S then g i else 0 := by
        simp [Finset.sum_ite_mem]
      rw [hs, Fin.sum_univ_three]
      change (if 0 ∈ S then a - r else 0) + (if 1 ∈ S then a else 0) +
        (if 2 ∈ S then a - r else 0) ≤ volume.real U
      by_cases e0 : 0 ∈ S <;> by_cases e1 : 1 ∈ S <;> by_cases e2 : 2 ∈ S <;>
        simp only [e0, e1, e2, if_true, if_false, add_zero, zero_add]
      · linarith only [both e0 e2]
      · linarith only [one e1, hrem 1, h1, ha]
      · linarith only [both e0 e2, ha]
      · linarith only [one e0, hrem 0, h0, ha]
      · linarith only [one e1, hrem 1, h1, ha]
      · linarith only [one e1, hrem 1, h1, hr, ha]
      · linarith only [one e2, hrem 2, h2, ha]
      · exact measureReal_nonneg
    obtain ⟨Q, hpair, hQ⟩ := MeasurableHall M hM hMu g hg hall
    have havoid (i) : Disjoint (Q i) C :=
      Set.disjoint_left.mpr fun _ hx ↦ ((hQ i).1 hx).2
    have hsub (i) : Q i ⊆ L i := (hQ i).1.trans Set.sdiff_subset
    have endpoint (i : Fin 3) (hi : i ≠ 1) (hc : C ⊆ L i) :
        Q i ∪ C ⊆ L i ∧ NullMeasurableSet (Q i ∪ C) volume ∧ volume.real (Q i ∪ C) = a := by
      refine ⟨Set.union_subset (hsub i) hc, (hQ i).2.1.union hC, ?_⟩
      rw [measureReal_union₀ hC (havoid i).aedisjoint (hfin ((hsub i).trans (hu i)))
        (hfin hCu), (hQ i).2.2]
      simp [g, hi, r]
    refine ⟨fun i ↦ if i = 1 then Q i else Q i ∪ C, ?_, ?_, ?_⟩
    · exact Set.disjoint_union_left.mpr ⟨hpair (by decide : (0 : Fin 3) ≠ 1), (havoid 1).symm⟩
    · exact Set.disjoint_union_right.mpr ⟨hpair (by decide : (1 : Fin 3) ≠ 2), havoid 1⟩
    · intro i
      rcases indices i with rfl | rfl | rfl
      · exact endpoint 0 (by decide) Set.inter_subset_left
      · exact ⟨hsub 1, (hQ 1).2⟩
      · exact endpoint 2 (by decide) Set.inter_subset_right
