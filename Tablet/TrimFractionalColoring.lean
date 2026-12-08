import Tablet.Demand
import Tablet.FractionalColoring
import Tablet.ExactPaletteSubset

open MeasureTheory

-- [TABLET NODE: TrimFractionalColoring]
theorem TrimFractionalColoring {V : Type*} {G : SimpleGraph V} (f : Demand V)
    (φ : FractionalColoring G) (hφ : ∀ v, ((f.val v : ℚ) : ℝ) ≤ volume.real (φ.colors v)) :
    ∃ ψ : FractionalColoring G,
      ∀ v, ψ.colors v ⊆ φ.colors v ∧ volume.real (ψ.colors v) = (f.val v : ℝ) := by
-- BODY
  classical
  have h (v : V) := ExactPaletteSubset (φ.measurable v) (φ.in_unit v)
    (by exact_mod_cast (f.property v).1) (hφ v)
  choose c hc B hcut hB hm he using h
  exact ⟨⟨B, fun v ↦ (hB v).trans (φ.in_unit v), hm,
    fun _ _ huv ↦ (φ.adj_disjoint huv).mono (hB _) (hB _)⟩, fun v ↦ ⟨hB v, he v⟩⟩
