import Tablet.MinimumBrooksCounterexample
import Tablet.InducedAdmissibleBrooksDemand
import Tablet.TrimFractionalColoring
import Tablet.AvailablePaletteMeasure
import Tablet.GlueFractionalColoring

open scoped BigOperators Classical

-- [TABLET NODE: ClosedNeighborhoodDemand]
theorem ClosedNeighborhoodDemand {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) (v : V) :
    1 < f.val v + ∑ u ∈ G.neighborFinset v, f.val u := by
-- BODY
  classical
  apply lt_of_not_ge
  intro hle
  let S : Set V := {w | w ≠ v}
  let : Fintype S := @Subtype.fintype V (· ∈ S) (fun w ↦ Classical.propDecidable (w ∈ S)) _
  let g : Demand S := ⟨fun w ↦ f.val w.val, fun w ↦ f.property w.val⟩
  have hcard : Fintype.card S < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun w ↦ w ∈ S) (x := v) (by simp [S])
  obtain ⟨φ, hφ⟩ := h.smaller hcard (G.induce S) g (InducedAdmissibleBrooksDemand h.admissible S)
  obtain ⟨ψ, hψ⟩ := TrimFractionalColoring g φ hφ
  let N := Finset.univ.filter (fun w : S ↦ G.Adj v w.val)
  let e := Function.Embedding.subtype (· ∈ S)
  have hmap : N.map e = G.neighborFinset v := by
    ext w
    rw [G.mem_neighborFinset]
    constructor
    · intro hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
      exact (Finset.mem_filter.mp hu).2
    · intro hw
      exact Finset.mem_map.mpr ⟨⟨w, hw.ne'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hsum : (∑ w ∈ N, MeasureTheory.volume.real (ψ.colors w)) =
      ∑ w ∈ G.neighborFinset v, (f.val w : ℝ) := by
    rw [← hmap, Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ ↦ (hψ w).2
  obtain ⟨hmeas, hbound⟩ := AvailablePaletteMeasure ψ v
  rw [hsum] at hbound
  have hreal : (f.val v : ℝ) + (∑ w ∈ G.neighborFinset v, (f.val w : ℝ)) ≤ 1 := by
    exact_mod_cast hle
  have hmass : (f.val v : ℝ) ≤ MeasureTheory.volume.real (AvailablePalette ψ v) :=
    (le_sub_iff_add_le.mpr hreal).trans hbound
  have heq (w : (Sᶜ : Set V)) : w.val = v := by simpa [S] using w.property
  let χ : FractionalColoring (G.induce Sᶜ) :=
    { colors := fun _ ↦ AvailablePalette ψ v
      in_unit := fun _ _ hx ↦ hx.1
      measurable := fun _ ↦ hmeas
      adj_disjoint := by
        intro a b hab
        have hab' : G.Adj a.val b.val := hab
        exact (hab'.ne ((heq a).trans (heq b).symm)).elim }
  obtain ⟨θ, hS, hcomp⟩ := GlueFractionalColoring ψ χ (by
    intro w
    rw [heq w])
  apply h.uncolorable
  refine ⟨θ, fun w ↦ ?_⟩
  by_cases hw : w ∈ S
  · rw [hS ⟨w, hw⟩, (hψ ⟨w, hw⟩).2]
  · rw [hcomp ⟨w, hw⟩]
    change (f.val w : ℝ) ≤ MeasureTheory.volume.real (AvailablePalette ψ v)
    rw [show w = v from heq ⟨w, hw⟩]
    exact hmass
