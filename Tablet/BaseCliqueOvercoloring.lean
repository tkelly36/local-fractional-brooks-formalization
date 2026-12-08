import Tablet.OvercoloringDemand
import Tablet.NoSimplicialVertex
import Tablet.BaseClique
import Tablet.TrimFractionalColoring

open MeasureTheory
open scoped Classical

-- [TABLET NODE: BaseCliqueOvercoloring]
theorem BaseCliqueOvercoloring {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) {K : Finset V} (hK : BaseClique G K) :
    let S := (K : Set V)ᶜ
    let H := G.induce S
    (∀ u : S, f.val u.val ≤ OvercoloringDemand H u ∧
      1 / ((H.degree u : ℚ) + 1) ≤ OvercoloringDemand H u) ∧
    ∃ ψ : FractionalColoring H, ∀ u, volume.real (ψ.colors u) = (OvercoloringDemand H u : ℝ) := by
-- BODY
  sorry
