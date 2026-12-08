import Tablet.Demand
import Tablet.LocalFractionalBrooks
import Tablet.ColoringIndependentBound

open MeasureTheory
open scoped BigOperators Classical

-- [TABLET NODE: LocalIndependenceBrooks]
theorem LocalIndependenceBrooks {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Demand V)
    (hdeg : ∀ v, f.val v ≤ 1 / ((G.degree v : ℚ) + 1 / 2))
    (hclique : ∀ K : Finset V, G.IsClique (K : Set V) → (∑ v ∈ K, f.val v) ≤ 1) :
    (∑ v, f.val v) ≤ (G.indepNum : ℚ) := by
-- BODY
  obtain ⟨φ, hφ⟩ := LocalFractionalBrooks G f hdeg hclique
  have hr : (∑ v, (f.val v : ℝ)) ≤ (G.indepNum : ℝ) :=
    (Finset.sum_le_sum fun v _ ↦ hφ v).trans (ColoringIndependentBound φ)
  exact_mod_cast hr
