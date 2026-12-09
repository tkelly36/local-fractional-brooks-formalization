import Tablet.AvailablePaletteMeasure
import Tablet.Demand
import Tablet.ExactPaletteSubset
import Tablet.GlueFractionalColoring

open MeasureTheory

-- [TABLET NODE: ReservedIndependentExtension]
theorem ReservedIndependentExtension {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    {S : Set V} (φ : FractionalColoring (G.induce S))
    (hφ : ∀ v, volume.real (φ.colors v) = (f.val v.val : ℝ))
    (A : Set V) (hdis : Disjoint A S) (hA : G.IsIndepSet A)
    {C : Set ℝ} (hm : NullMeasurableSet C volume)
    (hfit : ∀ a ∈ A, C ⊆ AvailablePalette φ a ∧ volume.real C ≤ (f.val a : ℝ) ∧
      (f.val a : ℝ) ≤ volume.real (AvailablePalette φ a)) :
    ∃ θ : FractionalColoring (G.induce (A ∪ S)),
      (∀ v, volume.real (θ.colors v) = (f.val v.val : ℝ)) ∧
      (∀ v : S, θ.colors ⟨v.val, Or.inr v.property⟩ = φ.colors v) ∧
      ∀ a : A, C ⊆ θ.colors ⟨a.val, Or.inl a.property⟩ := by
-- BODY
  classical
  have pick (a : A) : ∃ Q : Set ℝ, C ⊆ Q ∧ Q ⊆ AvailablePalette φ a.val ∧
      NullMeasurableSet Q volume ∧ volume.real Q = (f.val a.val : ℝ) := by
    obtain ⟨hC, hc, hl⟩ := hfit a.val a.property
    let L := AvailablePalette φ a.val
    have unit : L ⊆ Set.Icc 0 1 := Set.sdiff_subset
    have finiteMass {B : Set ℝ} (hb : B ⊆ Set.Icc 0 1) : volume B ≠ ⊤ :=
      measure_ne_top_of_subset hb (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hs := measureReal_inter_add_sdiff₀ (s := L) hm (finiteMass unit)
    rw [Set.inter_eq_right.mpr hC] at hs
    obtain ⟨_, _, B, _, hB, hmB, hmass⟩ := ExactPaletteSubset
      ((AvailablePaletteMeasure φ a.val).1.diff hm) (Set.sdiff_subset.trans unit) (sub_nonneg.mpr hc)
      (show (f.val a.val : ℝ) - volume.real C ≤ volume.real (L \ C) by linarith only [hs, hl])
    have hd : Disjoint C B := Set.disjoint_left.mpr fun _ hz hz' ↦ (hB hz').2 hz
    refine ⟨C ∪ B, Set.subset_union_left, Set.union_subset hC (hB.trans Set.sdiff_subset),
      hm.union hmB, ?_⟩
    rw [measureReal_union₀ hmB hd.aedisjoint (finiteMass (hC.trans unit))
      (finiteMass (hB.trans (Set.sdiff_subset.trans unit))), hmass]
    ring
  choose Q hCQ hLQ hmQ heQ using pick
  let D := A ∪ S
  let T : Set D := {v | v.val ∈ S}
  let old (v : T) : S := ⟨v.val.val, v.property⟩
  let back (v : S) : T := ⟨⟨v.val, Or.inr v.property⟩, v.property⟩
  let newV (v : (Tᶜ : Set D)) : A := ⟨v.val.val, v.val.property.resolve_right v.property⟩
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
  let ψ : FractionalColoring ((G.induce D).induce Tᶜ) :=
    { colors := fun v ↦ Q (newV v)
      in_unit := fun v ↦ (hLQ (newV v)).trans Set.sdiff_subset
      measurable := fun v ↦ hmQ (newV v)
      adj_disjoint := fun {a b} hab ↦ False.elim (hA (newV a).property (newV b).property
        (show G.Adj a.val.val b.val.val from hab).ne hab) }
  obtain ⟨θ, ho, hn⟩ := GlueFractionalColoring φ₀ ψ (fun v ↦ same v.val ▸ hLQ (newV v))
  refine ⟨θ, ?_, fun v ↦ ho (back v), ?_⟩
  · intro v
    by_cases hv : v ∈ T
    · rw [ho ⟨v, hv⟩]; exact hφ (old ⟨v, hv⟩)
    · rw [hn ⟨v, hv⟩]; exact heQ (newV ⟨v, hv⟩)
  · intro a
    have ha : (⟨a.val, Or.inl a.property⟩ : D) ∉ T := Set.disjoint_left.mp hdis a.property
    rw [hn ⟨_, ha⟩]
    exact hCQ a
