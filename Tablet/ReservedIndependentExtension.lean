import Tablet.AvailablePaletteMeasure
import Tablet.Demand
import Tablet.ExactPaletteSubset
import Tablet.GlueColoringsOnInducedUnion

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
  let ψ : FractionalColoring (G.induce A) :=
    ⟨Q, fun a ↦ (hLQ a).trans Set.sdiff_subset, hmQ, fun {a b} hab ↦
      False.elim (hA a.property b.property (show G.Adj a.val b.val from hab).ne hab)⟩
  obtain ⟨θ, ho, hn⟩ := GlueColoringsOnInducedUnion (Set.union_comm A S) hdis φ ψ hLQ
  refine ⟨θ, ?_, ho, fun a ↦ hn a ▸ hCQ a⟩
  rintro ⟨v, ha | hs⟩
  · exact (congrArg volume.real (hn ⟨v, ha⟩)).trans (heQ ⟨v, ha⟩)
  · exact (congrArg volume.real (ho ⟨v, hs⟩)).trans (hφ ⟨v, hs⟩)
