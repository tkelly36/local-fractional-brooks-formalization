import Tablet.Demand
import Tablet.FractionalColoring
import Tablet.PaletteCellPartition
import Tablet.MeasurableHall

open MeasureTheory
open scoped Classical

-- [TABLET NODE: GlueColoringsOnClique]
theorem GlueColoringsOnClique {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : Demand V) (S T : Set V) (hcover : S ∪ T = Set.univ)
    (hK : G.IsClique (S ∩ T))
    (hsep : ∀ ⦃u v⦄, u ∈ S \ T → v ∈ T \ S → ¬ G.Adj u v)
    (φ : FractionalColoring (G.induce S)) (ψ : FractionalColoring (G.induce T))
    (hφ : ∀ x, volume.real (φ.colors x) = (f.val x.val : ℝ))
    (hψ : ∀ x, volume.real (ψ.colors x) = (f.val x.val : ℝ)) :
    ∃ χ : FractionalColoring G, ∀ x, volume.real (χ.colors x) = (f.val x : ℝ) := by
-- BODY
  sorry
