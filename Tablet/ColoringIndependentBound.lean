import Tablet.FractionalColoring
import Tablet.PaletteCellPartition

open MeasureTheory
open scoped BigOperators ENNReal

-- [TABLET NODE: ColoringIndependentBound]
theorem ColoringIndependentBound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (φ : FractionalColoring G) : (∑ v, volume.real (φ.colors v)) ≤ (G.indepNum : ℝ) := by
-- BODY
  classical
  let P := PaletteCell φ.colors
  obtain ⟨hm, hd, hcover, hunion⟩ := PaletteCellPartition φ.colors φ.measurable φ.in_unit
  have hf (R : Finset V) : volume (P R) ≠ ∞ :=
    measure_ne_top_of_subset (fun _ hx ↦ hx.1) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hadd (s : Finset (Finset V)) : volume.real (⋃ R ∈ s, P R) = ∑ R ∈ s, volume.real (P R) :=
    measureReal_biUnion_finset₀ (fun _ _ _ _ h ↦ (hd h).aedisjoint) (fun R _ ↦ hm R)
      (fun R _ ↦ hf R)
  have htotal : ∑ R, volume.real (P R) = 1 := by
    rw [← hadd Finset.univ]
    simp only [P, Finset.mem_univ, Set.iUnion_true, hcover, Real.volume_real_Icc, sub_zero,
      max_eq_left zero_le_one]
  have hv (v : V) : volume.real (φ.colors v) = ∑ R, if v ∈ R then volume.real (P R) else 0 := by
    rw [← Finset.sum_filter, ← hadd, ← hunion v]
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard (R : Finset V) :
      (R.card : ℝ) * volume.real (P R) ≤ (G.indepNum : ℝ) * volume.real (P R) := by
    by_cases hR : (P R).Nonempty
    · obtain ⟨x, hx⟩ := hR
      have hi : G.IsIndepSet (R : Set V) := by
        intro u hu v hv' _ huv
        exact Set.disjoint_left.mp (φ.adj_disjoint huv) (hx.2 u |>.mp hu) (hx.2 v |>.mp hv')
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.card_le_indepNum) measureReal_nonneg
    · simp [Set.not_nonempty_iff_eq_empty.mp hR]
  calc
    (∑ v, volume.real (φ.colors v)) = ∑ v, ∑ R, if v ∈ R then volume.real (P R) else 0 :=
      Finset.sum_congr rfl (fun v _ ↦ hv v)
    _ = ∑ R, (R.card : ℝ) * volume.real (P R) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro R _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ R, (G.indepNum : ℝ) * volume.real (P R) := Finset.sum_le_sum (fun R _ ↦ hcard R)
    _ = (G.indepNum : ℝ) := by rw [← Finset.mul_sum, htotal, mul_one]
