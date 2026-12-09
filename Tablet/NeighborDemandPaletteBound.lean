import Tablet.AvailablePaletteMeasure
import Tablet.Demand

open MeasureTheory

-- [TABLET NODE: NeighborDemandPaletteBound]
lemma NeighborDemandPaletteBound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Set V} [Fintype S] [DecidableRel G.Adj] (f : Demand V)
    (φ : FractionalColoring (G.induce S)) (x : V)
    (hφ : ∀ y, volume.real (φ.colors y) = (f.val y.val : ℝ))
    (budget : f.val x + ((Finset.univ.filter (fun y : S ↦ G.Adj x y.val)).map
      (Function.Embedding.subtype (· ∈ S))).sum f.val ≤ 1) :
    (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x) := by
-- BODY
  rw [Finset.sum_map] at budget
  have h := (AvailablePaletteMeasure φ x).2
  simp_rw [hφ] at h
  refine (le_sub_iff_add_le.mpr ?_).trans h
  exact_mod_cast budget
