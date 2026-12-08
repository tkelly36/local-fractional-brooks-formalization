import Tablet.PaletteCellPartition
import Tablet.FinitePaletteSplit
import Tablet.FiniteHallAllocation

open MeasureTheory
open scoped BigOperators

-- [TABLET NODE: MeasurableHall]
theorem MeasurableHall {V : Type*} [Fintype V] (L : V → Set ℝ)
    (hL : ∀ v, NullMeasurableSet (L v) volume) (hunit : ∀ v, L v ⊆ Set.Icc 0 1)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hhall : ∀ S : Finset V, (∑ v ∈ S, g v) ≤ volume.real (⋃ v ∈ S, L v)) :
    ∃ P : V → Set ℝ, Pairwise (fun v w ↦ Disjoint (P v) (P w)) ∧
      ∀ v, P v ⊆ L v ∧ NullMeasurableSet (P v) volume ∧ volume.real (P v) = g v := by
-- BODY
  classical
  obtain ⟨hm, hd, _, hlist⟩ := PaletteCellPartition L hL hunit
  let cell := PaletteCell L
  have hunit' (T : Finset V) : cell T ⊆ Set.Icc 0 1 := fun _ hx ↦ hx.1
  have hfin (T : Finset V) : volume (cell T) ≠ ⊤ :=
    measure_ne_top_of_subset (hunit' T) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let touch (S : Finset V) := Finset.univ.filter (fun T : Finset V ↦ ∃ v ∈ S, v ∈ T)
  have hcuts (S : Finset V) : ∑ v ∈ S, g v ≤ ∑ T ∈ touch S, volume.real (cell T) := by
    have hU : (⋃ v ∈ S, L v) = ⋃ T ∈ touch S, cell T := by
      ext x
      simp only [Set.mem_iUnion, touch, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, hx⟩
        rw [← hlist v] at hx
        obtain ⟨T, hT, hx⟩ := Set.mem_iUnion₂.mp hx
        exact ⟨T, ⟨v, hv, hT⟩, hx⟩
      · rintro ⟨T, ⟨v, hv, hT⟩, hx⟩
        exact ⟨v, hv, (hx.2 v).mp hT⟩
    rw [← measureReal_biUnion_finset₀ (μ := volume) (f := cell)
      (fun _ _ _ _ h ↦ (hd h).aedisjoint) (fun T _ ↦ hm T) (fun T _ ↦ hfin T), ← hU]
    exact hhall S
  let rows (v : V) := Finset.univ.filter (fun T : Finset V ↦ v ∈ T)
  have allocation :
      ∃ a : Finset V → V → ℝ, (∀ T, ∀ v ∈ T, 0 ≤ a T v) ∧
        (∀ T, ∑ v ∈ T, a T v ≤ volume.real (cell T)) ∧
        ∀ v, ∑ T ∈ rows v, a T v = g v :=
    FiniteHallAllocation (fun T ↦ volume.real (cell T)) g (fun _ ↦ measureReal_nonneg) hg hcuts
  obtain ⟨a, ha, hcap, hfill⟩ := allocation
  choose B hdis hB using fun T ↦
    FinitePaletteSplit T (a T) (hm T) (hunit' T) (ha T) (hcap T)
  have eligible {T : Finset V} {v : V} (h : T ∈ rows v) : v ∈ T := (Finset.mem_filter.mp h).2
  let P (v : V) := ⋃ T ∈ rows v, B T v
  refine ⟨P, ?_, ?_⟩
  · intro v w hvw
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨T, hv, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨U, hw, hy⟩ := Set.mem_iUnion₂.mp hy
    by_cases he : T = U
    · subst U
      exact Set.disjoint_left.mp (hdis T (eligible hv) (eligible hw) hvw) hx hy
    · exact Set.disjoint_left.mp (hd he) ((hB T v (eligible hv)).1 hx) ((hB U w (eligible hw)).1 hy)
  · intro v
    refine ⟨?_, .iUnion fun T ↦ .iUnion fun hv ↦ (hB T v (eligible hv)).2.1, ?_⟩
    · intro x hx
      obtain ⟨T, hv, hx⟩ := Set.mem_iUnion₂.mp hx
      exact (((hB T v (eligible hv)).1 hx).2 v).mp (eligible hv)
    · change volume.real (⋃ T ∈ rows v, B T v) = g v
      rw [measureReal_biUnion_finset₀ (h := fun T hT ↦
        measure_ne_top_of_subset (hB T v (eligible hT)).1 (hfin T)), ← hfill v]
      · exact Finset.sum_congr rfl fun T hT ↦ (hB T v (eligible hT)).2.2
      · intro T hT U hU hne
        exact ((hd hne).mono (hB T v (eligible hT)).1 (hB U v (eligible hU)).1).aedisjoint
      · exact fun T hT ↦ (hB T v (eligible hT)).2.1
