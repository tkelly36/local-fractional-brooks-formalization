import Tablet.CyclePartTwoList
import Tablet.ReservedIndependentExtension

open MeasureTheory
open scoped Classical

-- [TABLET NODE: CycleLowPartCompletion]
theorem CycleLowPartCompletion {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) (h3 : (X ∩ P 3).Nonempty)
    {S : Set V} (hS : S ⊆ (↑(X ∩ P 3) : Set V)ᶜ)
    (hmiss : ∀ a ∉ S, a ∉ X ∩ P 3 → a ∈ P 2 ∩ X)
    (φ : FractionalColoring (G.induce S)) (hφ : ∀ a, volume.real (φ.colors a) = (f.val a.val : ℝ)) :
    ∃ ψ : FractionalColoring (G.induce (↑(X ∩ P 3) : Set V)ᶜ),
      (∀ a, volume.real (ψ.colors a) = (f.val a.val : ℝ)) ∧
      ∀ a : S, ψ.colors ⟨a.val, hS a.property⟩ = φ.colors a := by
-- BODY
  classical
  let D := (↑(X ∩ P 3) : Set V)ᶜ
  let R (U : Set V) := Finset.univ.filter (fun a ↦ a ∈ D ∧ a ∉ U)
  generalize hn : (R S).card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases done : S = D
    · subst S
      exact ⟨φ, hφ, fun _ ↦ rfl⟩
    have ex : ∃ a ∈ D, a ∉ S := by
      by_contra! hh
      exact done (Set.Subset.antisymm hS hh)
    obtain ⟨a, ha, haS⟩ := ex
    have dis : Disjoint S (↑(insert a (X ∩ P 3)) : Set V) :=
      Set.disjoint_left.mpr fun b hb hin ↦ (Finset.mem_insert.mp hin).elim
        (fun eq ↦ haS (eq ▸ hb)) (hS hb)
    have list := CyclePartTwoList h ht hP he h3 (hmiss a haS ha) dis φ hφ
    obtain ⟨θ, hθ, old, _⟩ := ReservedIndependentExtension φ hφ {a}
      (Set.disjoint_singleton_left.mpr haS) (Set.pairwise_singleton _ _)
      (C := ∅) nullMeasurableSet_empty (by
        rintro b (rfl : b = a)
        exact ⟨Set.empty_subset _, by simp only [measureReal_empty]; exact_mod_cast (f.property b).1,
          list⟩)
    have hsub : insert a S ⊆ D := Set.insert_subset ha hS
    have r : R (insert a S) = (R S).erase a := by
      ext b
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff, Finset.mem_erase]
      tauto
    have lt : (R (insert a S)).card < n := by
      rw [← hn, r]
      exact Finset.card_erase_lt_of_mem (by simp [R, ha, haS])
    obtain ⟨ψ, hψ, hold⟩ := ih _ lt hsub (fun b hb ↦ hmiss b (fun mem ↦ hb (Or.inr mem)))
      θ hθ rfl
    exact ⟨ψ, hψ, fun b ↦ (hold ⟨b.val, Or.inr b.property⟩).trans (old b)⟩
