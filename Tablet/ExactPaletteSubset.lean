import Tablet.Preamble
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory

-- [TABLET NODE: ExactPaletteSubset]
theorem ExactPaletteSubset {A : Set ℝ} (hA : NullMeasurableSet A volume)
    (hunit : A ⊆ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ volume.real A) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ B : Set ℝ,
      B = A ∩ Set.Icc 0 c ∧ B ⊆ A ∧ NullMeasurableSet B volume ∧ volume.real B = t := by
-- BODY
  let F (x : ℝ) := volume.real (A ∩ Set.Icc 0 x)
  have hf := measure_ne_top_of_subset hunit (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hab (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      0 ≤ F y - F x ∧ F y - F x ≤ y - x := by
    have hfin := measure_ne_top_of_subset (Set.inter_subset_left : A ∩ Set.Icc 0 y ⊆ A) hf
    have hsplit := measureReal_inter_add_sdiff (μ := volume) (s := A ∩ Set.Icc 0 y)
      (t := Set.Icc 0 x) measurableSet_Icc hfin
    have hsmall : (A ∩ Set.Icc 0 y) ∩ Set.Icc 0 x = A ∩ Set.Icc 0 x := by
      rw [Set.inter_assoc, Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right hxy)]
    have hlarge : (A ∩ Set.Icc 0 y) \ Set.Icc 0 x ⊆ Set.Ioc x y := by
      intro z hz
      exact ⟨lt_of_not_ge (fun hzx ↦ hz.2 ⟨hz.1.2.1, hzx⟩), hz.1.2.2⟩
    have hne : volume (Set.Ioc x y) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hbound := measureReal_mono (μ := volume) hlarge hne
    rw [Real.volume_real_Ioc_of_le hxy] at hbound
    rw [hsmall] at hsplit
    change F x + _ = F y at hsplit
    have hnonneg : 0 ≤ volume.real ((A ∩ Set.Icc 0 y) \ Set.Icc 0 x) := measureReal_nonneg
    constructor <;> linarith
  have hL : LipschitzOnWith 1 F (Set.Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with h | h
    · rw [abs_sub_comm (F x) (F y), abs_sub_comm x y,
        abs_of_nonneg (hab x y hx.1 h).1, abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hab x y hx.1 h).2
    · rw [abs_of_nonneg (hab y x hy.1 h).1, abs_of_nonneg (sub_nonneg.mpr h)]
      exact (hab y x hy.1 h).2
  have hzero : F 0 = 0 := by
    change volume.real (A ∩ Set.Icc 0 0) = 0
    rw [Set.Icc_self]
    apply le_antisymm _ measureReal_nonneg
    simpa [Measure.real] using (measureReal_mono (μ := volume)
      (Set.inter_subset_right : A ∩ {0} ⊆ {0}) (by simp))
  have hone : F 1 = volume.real A := by
    exact congrArg volume.real (Set.inter_eq_left.mpr hunit)
  have hmem : t ∈ Set.Icc (F 0) (F 1) := by rw [hzero, hone]; exact ⟨ht, hle⟩
  obtain ⟨c, hc, hFc⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hL.continuousOn hmem
  exact ⟨c, hc, A ∩ Set.Icc 0 c, rfl, Set.inter_subset_left,
    hA.inter measurableSet_Icc.nullMeasurableSet, hFc⟩
