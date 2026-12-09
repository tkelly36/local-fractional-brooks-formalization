import Tablet.FractionalColoring
import Tablet.PaletteCell
import Tablet.PaletteCellPartition

open MeasureTheory
open scoped Classical

-- [TABLET NODE: CliquePaletteTraceMasses]
theorem CliquePaletteTraceMasses {V J : Type*} [Fintype V] [Fintype J]
    [DecidableEq V] [DecidableEq J] {G : SimpleGraph V}
    (φ : FractionalColoring G) (i : J → V) (hcl : Pairwise fun j k ↦ G.Adj (i j) (i k)) :
    ∃ (a : Finset V → ℝ) (t : Finset V → Option J),
      (∀ R, a R = volume.real (PaletteCell φ.colors R)) ∧
      (∀ R, 0 ≤ a R) ∧ (∑ R, a R) = 1 ∧
      (∀ v, (∑ R, if v ∈ R then a R else 0) = volume.real (φ.colors v)) ∧
      (∀ R, a R ≠ 0 → ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v) ∧
      (∀ R, a R ≠ 0 → ∀ j, t R = some j ↔ i j ∈ R) ∧
      ∀ k, (∑ R, if t R = k then a R else 0) =
        k.elim (1 - ∑ j, volume.real (φ.colors (i j))) (fun j ↦ volume.real (φ.colors (i j))) := by
-- BODY
  classical
  let C := PaletteCell φ.colors
  let a (R : Finset V) := volume.real (C R)
  obtain ⟨hm, hd, hcover, hvertex⟩ := PaletteCellPartition φ.colors φ.measurable φ.in_unit
  have hadd (s : Finset (Finset V)) : volume.real (⋃ R ∈ s, C R) = ∑ R ∈ s, a R :=
    measureReal_biUnion_finset₀ (fun _ _ _ _ h ↦ (hd h).aedisjoint) (fun R _ ↦ hm R)
      (fun R _ ↦ measure_ne_top_of_subset (show C R ⊆ Set.Icc 0 1 from fun _ hx ↦ hx.1)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have htotal : ∑ R, a R = 1 := by
    rw [← hadd]
    simp [C, hcover, Real.volume_real_Icc]
  have hv (v : V) : (∑ R, if v ∈ R then a R else 0) = volume.real (φ.colors v) := by
    rw [← Finset.sum_filter, ← hadd, ← hvertex v]
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  have hind (R : Finset V) (hR : a R ≠ 0) (u) (hu : u ∈ R) (v) (hv : v ∈ R) :
      ¬ G.Adj u v := by
    have hn : (C R).Nonempty := by
      by_contra h
      exact hR (by simp [a, Set.not_nonempty_iff_eq_empty.mp h])
    obtain ⟨x, hx⟩ := hn
    exact fun e ↦ Set.disjoint_left.mp (φ.adj_disjoint e) ((hx.2 u).mp hu) ((hx.2 v).mp hv)
  let t (R : Finset V) : Option J :=
    if h : ∃ j, i j ∈ R then some h.choose else none
  have ht (R : Finset V) (hR : a R ≠ 0) (j : J) : t R = some j ↔ i j ∈ R := by
    by_cases h : ∃ k, i k ∈ R
    · simp only [t, dif_pos h, Option.some.injEq]
      refine ⟨fun e ↦ e ▸ h.choose_spec, fun hj ↦ ?_⟩
      exact Classical.byContradiction fun e ↦ hind R hR _ h.choose_spec _ hj (hcl e)
    · simp [t, h, show i j ∉ R from fun hj ↦ h ⟨j, hj⟩]
  let m (k : Option J) := ∑ R, if t R = k then a R else 0
  have hs (j : J) : m (some j) = volume.real (φ.colors (i j)) := by
    rw [← hv]
    apply Finset.sum_congr rfl
    intro R _
    by_cases hR : a R = 0
    · simp [hR]
    · simp only [ht R hR j]
  have hall : ∑ k, m k = 1 := by
    dsimp only [m]
    rw [Finset.sum_comm]
    simpa using htotal
  refine ⟨a, t, fun _ ↦ rfl, fun _ ↦ measureReal_nonneg, htotal, hv, hind, ht, ?_⟩
  intro k
  cases k with
  | some j => exact hs j
  | none =>
    change m none = 1 - _
    rw [Fintype.sum_option] at hall
    simp only [hs] at hall
    linarith
