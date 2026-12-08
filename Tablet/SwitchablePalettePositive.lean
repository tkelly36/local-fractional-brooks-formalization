import Tablet.SwitchablePalette
import Tablet.BaseCliqueListDeficit
import Tablet.BaseCliqueThroughVertex
import Tablet.MinimumNeighborDegree

open MeasureTheory
open scoped Classical

-- [TABLET NODE: SwitchablePalettePositive]
theorem SwitchablePalettePositive {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) (φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hφ : ∀ u, volume.real (φ.colors u) = (f.val u.val : ℝ))
    (u : ((K : Set V)ᶜ : Set V)) {v : V} (hv : v ∈ K) (huv : G.Adj v u.val) :
    0 < volume.real (SwitchablePalette φ u v) := by
-- BODY
  sorry
