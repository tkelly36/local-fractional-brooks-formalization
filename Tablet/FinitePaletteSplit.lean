import Tablet.ExactPaletteSubset

open MeasureTheory
open scoped BigOperators

-- [TABLET NODE: FinitePaletteSplit]
theorem FinitePaletteSplit {V : Type*} (s : Finset V) (a : V → ℝ)
    {A : Set ℝ} (hA : NullMeasurableSet A volume) (hunit : A ⊆ Set.Icc 0 1)
    (ha : ∀ v ∈ s, 0 ≤ a v) (hcap : ∑ v ∈ s, a v ≤ volume.real A) :
    ∃ B : V → Set ℝ, (s : Set V).PairwiseDisjoint B ∧
      ∀ v ∈ s, B v ⊆ A ∧ NullMeasurableSet (B v) volume ∧ volume.real (B v) = a v := by
-- BODY
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => exact ⟨fun _ ↦ ∅, by simp, by simp⟩
  | @insert v s hv ih =>
    rw [Finset.sum_insert hv] at hcap
    have has (w) (hw : w ∈ s) := ha w (Finset.mem_insert_of_mem hw)
    have hle : a v ≤ volume.real A := by
      linarith [Finset.sum_nonneg has]
    obtain ⟨c, _, B, rfl, hBA, hm, he⟩ :=
      ExactPaletteSubset hA hunit (ha v (Finset.mem_insert_self ..)) hle
    let D := A \ Set.Icc 0 c
    have hfin := measure_ne_top_of_subset hunit
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have hcut := measureReal_inter_add_sdiff (μ := volume) (s := A)
      (t := Set.Icc 0 c) measurableSet_Icc hfin
    have hrest : ∑ w ∈ s, a w ≤ volume.real D := by dsimp [D]; linarith
    obtain ⟨C, hd, hC⟩ := ih (hA.diff measurableSet_Icc.nullMeasurableSet)
      (Set.sdiff_subset.trans hunit) has hrest
    let F (w : V) := if w = v then A ∩ Set.Icc 0 c else C w
    have hsep (w) (hw : w ∈ s) : Disjoint (A ∩ Set.Icc 0 c) (C w) :=
      Set.disjoint_left.mpr fun _ hx hy ↦ ((hC w hw).1 hy).2 hx.2
    refine ⟨F, ?_, ?_⟩
    · intro i hi j hj hij
      change Disjoint (F i) (F j)
      by_cases hiv : i = v
      · subst i
        have hj' := Finset.mem_of_mem_insert_of_ne hj hij.symm
        simpa [F, hij.symm] using hsep j hj'
      · have hi' := Finset.mem_of_mem_insert_of_ne hi hiv
        by_cases hjv : j = v
        · subst j
          simpa [F, hiv] using (hsep i hi').symm
        · have hj' := Finset.mem_of_mem_insert_of_ne hj hjv
          simpa [F, hiv, hjv, Function.onFun] using hd hi' hj' hij
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa [F] using And.intro hBA (And.intro hm he)
      · have hwv : w ≠ v := fun e ↦ hv (e ▸ hw)
        simpa [F, hwv] using And.intro ((hC w hw).1.trans Set.sdiff_subset) (hC w hw).2
