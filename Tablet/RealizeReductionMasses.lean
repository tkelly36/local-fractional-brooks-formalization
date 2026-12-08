import Tablet.Demand
import Tablet.FractionalColoring
import Tablet.MeasurableHall

open MeasureTheory Classical

-- [TABLET NODE: RealizeReductionMasses]
theorem RealizeReductionMasses {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : Demand V) (ψ : FractionalColoring G) (b : Finset V × Finset V → ℝ)
    (hn : ∀ p, 0 ≤ b p) (hz : ∀ T R, ¬ R ⊆ T → b (T, R) = 0)
    (hr : ∀ T, ∑ R, b (T, R) = volume.real (PaletteCell ψ.colors T))
    (hv : ∀ v : V, ∑ p ∈ Finset.univ.filter (fun p : Finset V × Finset V ↦ v ∈ p.2),
      b p = (f.val v : ℝ)) :
    ∃ φ : FractionalColoring G, (∀ v, φ.colors v ⊆ ψ.colors v) ∧
      (∀ v, volume.real (φ.colors v) = (f.val v : ℝ)) ∧
      ∀ T R, volume.real (PaletteCell ψ.colors T ∩ PaletteCell φ.colors R) = b (T, R) := by
-- BODY
  classical
  let C := PaletteCell ψ.colors
  obtain ⟨hm, hd, _, _⟩ := PaletteCellPartition ψ.colors ψ.measurable ψ.in_unit
  have hu (T : Finset V) : C T ⊆ Set.Icc 0 1 := fun _ hx ↦ hx.1
  have hf (T : Finset V) : volume (C T) ≠ ⊤ := measure_ne_top_of_subset (hu T)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hall (T : Finset V) (s : Finset (Finset V)) :
      ∑ R ∈ s, b (T, R) ≤ volume.real (⋃ _ ∈ s, C T) := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨R, hR⟩
    · simp
    · have he : (⋃ _ ∈ s, C T) = C T :=
        Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.iUnion_subset fun _ ↦ Set.Subset.rfl)
          (Set.subset_iUnion_of_subset R (Set.subset_iUnion_of_subset hR Set.Subset.rfl))
      rw [he, ← hr]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ hn (T, i)
  choose D hdis hD using fun T ↦ MeasurableHall (fun _ : Finset V ↦ C T)
    (fun _ ↦ hm T) (fun _ ↦ hu T) (fun R ↦ b (T, R)) (fun R ↦ hn (T, R)) (hall T)
  -- A zero-mass selection need not be empty. Discard ineligible selections pointwise.
  let B (p : Finset V × Finset V) := if p.2 ⊆ p.1 then D p.1 p.2 else ∅
  have hBD (p) : B p ⊆ D p.1 p.2 := by dsimp [B]; split <;> simp
  have hBC (p) := (hBD p).trans (hD p.1 p.2).1
  have hBm (p) : NullMeasurableSet (B p) volume := by
    dsimp [B]; split <;> first | exact (hD _ _).2.1 | exact MeasurableSet.empty.nullMeasurableSet
  have hBb (p) : volume.real (B p) = b p := by
    rcases p with ⟨T, R⟩
    by_cases h : R ⊆ T
    · simpa [B, h] using (hD T R).2.2
    · simp [B, h, hz T R h]
  have hBd : Pairwise (fun p q ↦ Disjoint (B p) (B q)) := by
    rintro ⟨T, R⟩ ⟨U, Q⟩ h
    by_cases he : T = U
    · subst U
      have hRQ : R ≠ Q := fun e ↦ h (congrArg (fun r ↦ (T, r)) e)
      exact (hdis T hRQ).mono (hBD _) (hBD _)
    · exact (hd he).mono (hBC _) (hBC _)
  let sel (v : V) := Finset.univ.filter (fun p : Finset V × Finset V ↦ v ∈ p.2)
  let P (v : V) := ⋃ p ∈ sel v, B p
  have hP (v) : P v ⊆ ψ.colors v := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp hx
    have hel : p.2 ⊆ p.1 := by by_contra h; simp [B, h] at hx
    exact ((hBC p hx).2 v).mp (hel (Finset.mem_filter.mp hp).2)
  let φ : FractionalColoring G := ⟨P, fun v ↦ (hP v).trans (ψ.in_unit v),
    fun _ ↦ .iUnion fun p ↦ .iUnion fun _ ↦ hBm p,
    fun _ _ h ↦ (ψ.adj_disjoint h).mono (hP _) (hP _)⟩
  refine ⟨φ, hP, ?_, ?_⟩
  · intro v
    change volume.real (⋃ p ∈ sel v, B p) = _
    rw [measureReal_biUnion_finset₀ (fun _ _ _ _ h ↦ (hBd h).aedisjoint)
      (fun p _ ↦ hBm p) (fun p _ ↦ measure_ne_top_of_subset (hBC p) (hf p.1))]
    simpa only [hBb] using hv v
  · -- Each piece is in its prescribed joint cell; the equal row totals force equality of masses.
    intro T
    let J (R : Finset V) := C T ∩ PaletteCell φ.colors R
    obtain ⟨hm', hd', hall', _⟩ := PaletteCellPartition φ.colors φ.measurable φ.in_unit
    have hu' : (⋃ R ∈ (Finset.univ : Finset (Finset V)), J R) = C T := by
      simp only [Finset.mem_univ, Set.iUnion_true, J, ← Set.inter_iUnion, hall']
      exact Set.inter_eq_left.mpr (hu T)
    have hsum : ∑ R, volume.real (J R) = volume.real (C T) := by
      rw [← hu', measureReal_biUnion_finset₀ (f := J)
        (fun _ _ _ _ h ↦ ((hd' h).mono Set.inter_subset_right Set.inter_subset_right).aedisjoint)
        (fun R _ ↦ (hm T).inter (hm' R))
        (fun _ _ ↦ measure_ne_top_of_subset Set.inter_subset_left (hf T))]
    have hle (R) : b (T, R) ≤ volume.real (J R) := by
      rw [← hBb]
      apply measureReal_mono _ (measure_ne_top_of_subset Set.inter_subset_left (hf T))
      intro x hx
      refine ⟨hBC _ hx, hu T (hBC _ hx), fun v ↦ ⟨fun hvR ↦ ?_, fun hy ↦ ?_⟩⟩
      · exact Set.mem_iUnion₂.mpr ⟨(T, R), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvR⟩, hx⟩
      · obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp (show x ∈ P v from hy)
        have he : p = (T, R) := by
          by_contra h
          exact Set.disjoint_left.mp (hBd h) hy hx
        subst p
        exact (Finset.mem_filter.mp hp).2
    have he := (Finset.sum_eq_sum_iff_of_le (fun R (_ : R ∈ Finset.univ) ↦ hle R)).mp
      ((hr T).trans hsum.symm)
    exact fun R ↦ (he R (Finset.mem_univ _)).symm
