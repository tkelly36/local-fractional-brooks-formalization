import Tablet.SpecialPalette
import Tablet.SwitchablePalettePositive
import Tablet.OptimizedReduction

open MeasureTheory
open scoped Classical

-- [TABLET NODE: LostPaletteSpecial]
theorem LostPaletteSpecial {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K)
    (ψ φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hopt : OptimizedReduction ⟨fun u ↦ f.val u.val, fun u ↦ f.property u.val⟩ ψ φ)
    (u : ((K : Set V)ᶜ : Set V)) (hu : ∃ v ∈ K, G.Adj u.val v) :
    volume.real ((ψ.colors u \ φ.colors u) \ SpecialPalette φ u.val) = 0 := by
-- BODY
  sorry
