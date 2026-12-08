import Tablet.LostPaletteSpecial

open MeasureTheory
open scoped Classical

-- [TABLET NODE: LostPalettesDisjoint]
theorem LostPalettesDisjoint {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K)
    (ψ φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hopt : OptimizedReduction ⟨fun u ↦ f.val u.val, fun u ↦ f.property u.val⟩ ψ φ)
    (u w : ((K : Set V)ᶜ : Set V)) (huw : u ≠ w)
    (hu : ∃ v ∈ K, G.Adj u.val v) (hw : ∃ v ∈ K, G.Adj w.val v) :
    volume.real ((ψ.colors u \ φ.colors u) ∩ (ψ.colors w \ φ.colors w)) = 0 := by
-- BODY
  sorry
