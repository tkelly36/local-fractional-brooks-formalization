import Tablet.PaletteCell

open MeasureTheory

-- [TABLET NODE: PaletteCellPartition]
theorem PaletteCellPartition {V : Type*} [Fintype V] (P : V → Set ℝ)
    (hP : ∀ v, NullMeasurableSet (P v) volume) (hunit : ∀ v, P v ⊆ Set.Icc 0 1) :
    (∀ R, NullMeasurableSet (PaletteCell P R) volume) ∧
    Pairwise (fun R T ↦ Disjoint (PaletteCell P R) (PaletteCell P T)) ∧
    (⋃ R, PaletteCell P R) = Set.Icc 0 1 ∧
    ∀ v, (⋃ R, ⋃ (_ : v ∈ R), PaletteCell P R) = P v := by
-- BODY
  classical
  let pattern (x : ℝ) := Finset.univ.filter (fun v ↦ x ∈ P v)
  have hpattern (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : x ∈ PaletteCell P (pattern x) :=
    ⟨hx, by simp [pattern]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    have hcell : PaletteCell P R = Set.Icc 0 1 ∩ ⋂ v, (if v ∈ R then P v else (P v)ᶜ) := by
      ext x
      simp only [PaletteCell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      apply and_congr_right'
      apply forall_congr'
      intro v
      by_cases hv : v ∈ R <;> simp [hv]
    rw [hcell]
    exact measurableSet_Icc.nullMeasurableSet.inter (.iInter fun v ↦ by
      split <;> [exact hP v; exact (hP v).compl])
  · intro R T hRT
    refine Set.disjoint_left.mpr fun x hR hT ↦ hRT ?_
    exact Finset.ext fun v ↦ (hR.2 v).trans (hT.2 v).symm
  · ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.1, fun hx ↦ ⟨_, hpattern x hx⟩⟩
  · intro v
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨_, hv, hx⟩ ↦ (hx.2 v).mp hv,
      fun hx ↦ ⟨_, by simp [pattern, hx], hpattern x (hunit v hx)⟩⟩
