import Tablet.LostPalettesDisjoint
import Tablet.BaseCliqueNeighbors

open MeasureTheory
open scoped Classical

-- [TABLET NODE: LostMassListBound]
theorem LostMassListBound {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K)
    (ψ φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hopt : OptimizedReduction ⟨fun u ↦ f.val u.val, fun u ↦ f.property u.val⟩ ψ φ)
    {v : V} (hv : v ∈ K) :
    let T := ((BaseCliqueNeighbors G K).2.filter (fun u ↦ ¬ G.Adj u v)).subtype
      (· ∈ (K : Set V)ᶜ)
    volume.real (AvailablePalette φ v) +
      ∑ u ∈ T, (volume.real (ψ.colors u) - (f.val u.val : ℝ)) ≤
      volume.real (⋃ w ∈ (K : Set V), AvailablePalette φ w) := by
-- BODY
  classical
  intro T
  let S := (K : Set V)ᶜ
  let L := ⋃ w ∈ (K : Set V), AvailablePalette φ w
  let lost (u : S) := ψ.colors u \ φ.colors u
  let B (u : S) := lost u ∩ SpecialPalette φ u.val
  let W := ⋃ u ∈ T, B u
  have hfin {D : Set ℝ} (hD : D ⊆ Set.Icc 0 1) : volume D ≠ ⊤ :=
    measure_ne_top_of_subset hD (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hLunit : L ⊆ Set.Icc 0 1 :=
    Set.iUnion_subset fun _ ↦ Set.iUnion_subset fun _ ↦ Set.sdiff_subset
  have hLmeas (E : Set V) : NullMeasurableSet (⋃ w ∈ E, AvailablePalette φ w) volume :=
    NullMeasurableSet.iUnion fun w ↦ NullMeasurableSet.iUnion fun _ ↦
      (AvailablePaletteMeasure φ w).1
  have hsp (u : S) : NullMeasurableSet (SpecialPalette φ u.val) volume :=
    (hLmeas _).diff (hLmeas _)
  have hBm (u : S) : NullMeasurableSet (B u) volume :=
    ((ψ.measurable u).diff (φ.measurable u)).inter (hsp u)
  have hT {u : S} (hu : u ∈ T) : (∃ w ∈ K, G.Adj u.val w) ∧ ¬ G.Adj u.val v := by
    have hh : u.val ∈ (BaseCliqueNeighbors G K).2 ∧ ¬ G.Adj u.val v := by
      simpa only [T, Finset.mem_subtype, Finset.mem_filter] using hu
    exact ⟨(Finset.mem_filter.mp hh.1).2.2.1, hh.2⟩
  have hmass (u : S) (hu : u ∈ T) :
      volume.real (B u) = volume.real (ψ.colors u) - (f.val u.val : ℝ) := by
    have hi := measureReal_inter_add_sdiff₀ (s := lost u) (hsp u)
      (hfin (Set.sdiff_subset.trans (ψ.in_unit u)))
    have hj := measureReal_inter_add_sdiff₀ (φ.measurable u) (hfin (ψ.in_unit u))
    rw [Set.inter_eq_right.mpr (hopt.subcolors u), hopt.exact_mass] at hj
    have hz := LostPaletteSpecial h ht hK ψ φ hopt u (hT hu).1
    change volume.real (lost u \ SpecialPalette φ u.val) = 0 at hz
    change volume.real (B u) + _ = _ at hi
    change (f.val u.val : ℝ) + volume.real (lost u) = _ at hj
    linarith only [hi, hj, hz]
  have hW : W ⊆ L \ AvailablePalette φ v := by
    intro x hx
    obtain ⟨u, hu, hb⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w, hw, hwL⟩ := Set.mem_iUnion₂.mp hb.2.1
    exact ⟨Set.mem_iUnion₂.mpr ⟨w, hw.1, hwL⟩, fun hxv ↦
      hb.2.2 (Set.mem_iUnion₂.mpr ⟨v, ⟨hv, (hT hu).2⟩, hxv⟩)⟩
  have hsum : volume.real W = ∑ u ∈ T, volume.real (B u) := by
    apply measureReal_biUnion_finset₀ _ (fun u _ ↦ hBm u)
      (fun u _ ↦ hfin (fun _ hx ↦ ψ.in_unit u hx.1.1))
    intro u hu w hw hne
    have hz := (measureReal_eq_zero_iff
      (hfin (show lost u ∩ lost w ⊆ _ from fun _ hx ↦ ψ.in_unit u hx.1.1))).mp
      (LostPalettesDisjoint h ht hK ψ φ hopt u w hne (hT hu).1 (hT hw).1)
    exact measure_mono_null (show B u ∩ B w ⊆ lost u ∩ lost w from
      fun _ hx ↦ ⟨hx.1.1, hx.2.1⟩) hz
  have hvL : AvailablePalette φ v ⊆ L := fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨v, hv, hx⟩
  have hsplit := measureReal_inter_add_sdiff₀ (AvailablePaletteMeasure φ v).1 (hfin hLunit)
  rw [Set.inter_eq_right.mpr hvL] at hsplit
  have hb := measureReal_mono hW (hfin (Set.sdiff_subset.trans hLunit))
  rw [hsum, Finset.sum_congr rfl hmass] at hb
  exact (add_le_add le_rfl hb).trans_eq hsplit
