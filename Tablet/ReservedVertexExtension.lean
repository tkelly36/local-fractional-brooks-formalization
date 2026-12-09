import Tablet.AvailablePaletteMeasure
import Tablet.ExactPaletteSubset
import Tablet.GlueFractionalColoring
import Tablet.Demand

open MeasureTheory

-- [TABLET NODE: ReservedVertexExtension]
theorem ReservedVertexExtension {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    {S : Set V} (φ : FractionalColoring (G.induce S))
    (hφ : ∀ v, volume.real (φ.colors v) = (f.val v.val : ℝ))
    {x : V} (hx : x ∉ S) {C : Set ℝ} (hm : NullMeasurableSet C volume)
    (hC : C ⊆ AvailablePalette φ x)
    (hc : volume.real C ≤ (f.val x : ℝ)) (hl : (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x)) :
    ∃ θ : FractionalColoring (G.induce (insert x S)),
      (∀ v, volume.real (θ.colors v) = (f.val v.val : ℝ)) ∧
      (∀ v : S, θ.colors ⟨v.val, Set.mem_insert_of_mem _ v.property⟩ = φ.colors v) ∧
      C ⊆ θ.colors ⟨x, Set.mem_insert _ _⟩ := by
-- BODY
  classical
  let L := AvailablePalette φ x
  have unit : L ⊆ Set.Icc 0 1 := Set.sdiff_subset
  have finiteMass {A : Set ℝ} (ha : A ⊆ Set.Icc 0 1) : volume A ≠ ⊤ :=
    measure_ne_top_of_subset ha (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hs := measureReal_inter_add_sdiff₀ (s := L) hm (finiteMass unit)
  rw [Set.inter_eq_right.mpr hC] at hs
  obtain ⟨_, _, B, _, hB, hmB, hmass⟩ := ExactPaletteSubset
    ((AvailablePaletteMeasure φ x).1.diff hm) (Set.sdiff_subset.trans unit) (sub_nonneg.mpr hc)
    (show (f.val x : ℝ) - volume.real C ≤ volume.real (L \ C) by linarith only [hs, hl])
  let A := C ∪ B
  have hA : A ⊆ L := Set.union_subset hC (hB.trans Set.sdiff_subset)
  have mA : volume.real A = (f.val x : ℝ) := by
    have hd : Disjoint C B := Set.disjoint_left.mpr fun _ hz hz' ↦ (hB hz').2 hz
    dsimp only [A]
    rw [measureReal_union₀ hmB hd.aedisjoint (finiteMass (hC.trans unit))
      (finiteMass (hB.trans (Set.sdiff_subset.trans unit))), hmass]
    ring
  let D := insert x S
  let T : Set D := {v | v.val ∈ S}
  let old (v : T) : S := ⟨v.val.val, v.property⟩
  let back (v : S) : T := ⟨⟨v.val, Set.mem_insert_of_mem _ v.property⟩, v.property⟩
  let φ₀ : FractionalColoring ((G.induce D).induce T) :=
    { colors := fun v ↦ φ.colors (old v)
      in_unit := fun v ↦ φ.in_unit (old v)
      measurable := fun v ↦ φ.measurable (old v)
      adj_disjoint := fun {a b} hab ↦ φ.adj_disjoint (u := old a) (v := old b) hab }
  have same (v : D) : AvailablePalette φ₀ v = AvailablePalette φ v.val := by
    unfold AvailablePalette
    congr 1
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun z ↦ Set.subset_iUnion_of_subset (old z) fun _ hz ↦ hz
    · exact Set.iUnion_subset fun z ↦ Set.subset_iUnion_of_subset (back z) fun _ hz ↦ hz
  have new_eq (v : (Tᶜ : Set D)) : v.val.val = x :=
    (Set.mem_insert_iff.mp v.val.property).resolve_right v.property
  let ψ : FractionalColoring ((G.induce D).induce Tᶜ) :=
    { colors := fun _ ↦ A
      in_unit := fun _ ↦ hA.trans unit
      measurable := fun _ ↦ hm.union hmB
      adj_disjoint := fun {a b} hab ↦
        ((show G.Adj a.val.val b.val.val from hab).ne ((new_eq a).trans (new_eq b).symm)).elim }
  obtain ⟨θ, ho, hn⟩ := GlueFractionalColoring φ₀ ψ (fun v ↦ by
    rw [same, new_eq v]; exact hA)
  refine ⟨θ, ?_, fun v ↦ ho (back v), ?_⟩
  · intro v
    by_cases hv : v ∈ T
    · rw [ho ⟨v, hv⟩]; exact hφ (old ⟨v, hv⟩)
    · rw [hn ⟨v, hv⟩]
      exact (new_eq ⟨v, hv⟩).symm ▸ mA
  · rw [hn ⟨⟨x, Set.mem_insert _ _⟩, hx⟩]
    exact Set.subset_union_left
