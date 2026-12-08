import Tablet.AvailablePalette

open MeasureTheory
open scoped BigOperators

-- [TABLET NODE: AvailablePaletteMeasure]
theorem AvailablePaletteMeasure {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Set V} [Fintype S] [DecidableRel G.Adj]
    (φ : FractionalColoring (G.induce S)) (v : V) :
    NullMeasurableSet (AvailablePalette φ v) volume ∧
    1 - (∑ u ∈ Finset.univ.filter (fun u : S ↦ G.Adj v u.val), volume.real (φ.colors u)) ≤
      volume.real (AvailablePalette φ v) := by
-- BODY
  let N := Finset.univ.filter (fun u : S ↦ G.Adj v u.val)
  let W := ⋃ u ∈ N, φ.colors u
  have hpalette : AvailablePalette φ v = Set.Icc 0 1 \ W := by
    simp only [AvailablePalette, W, N, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmeas : NullMeasurableSet W volume :=
    NullMeasurableSet.iUnion fun u ↦ NullMeasurableSet.iUnion fun _ ↦ φ.measurable u
  have hsub : W ⊆ Set.Icc 0 1 :=
    Set.iUnion_subset fun u ↦ Set.iUnion_subset fun _ ↦ φ.in_unit u
  rw [hpalette]
  refine ⟨measurableSet_Icc.nullMeasurableSet.diff hmeas, ?_⟩
  have hfin : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hsplit := measureReal_inter_add_sdiff₀ hmeas hfin
  rw [Set.inter_eq_right.mpr hsub, Real.volume_real_Icc_of_le zero_le_one, sub_zero] at hsplit
  have hbound : volume.real W ≤ ∑ u ∈ N, volume.real (φ.colors u) :=
    measureReal_biUnion_finset_le N φ.colors
  change 1 - (∑ u ∈ N, volume.real (φ.colors u)) ≤ volume.real (Set.Icc 0 1 \ W)
  linarith only [hsplit, hbound]
