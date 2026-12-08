import Tablet.Demand
import Tablet.AvailablePalette

open MeasureTheory
open scoped BigOperators

-- [TABLET NODE: OptimizedReduction]
structure OptimizedReduction {V : Type*} {G : SimpleGraph V} {S : Set V}
    [Fintype (Sᶜ : Set V)] (f : Demand S)
    (ψ φ : FractionalColoring (G.induce S)) : Prop where
-- BODY
  subcolors : ∀ v, φ.colors v ⊆ ψ.colors v
  exact_mass : ∀ v, volume.real (φ.colors v) = (f.val v : ℝ)
  optimal : ∀ θ : FractionalColoring (G.induce S),
    (∀ v, θ.colors v ⊆ ψ.colors v) →
    (∀ v, volume.real (θ.colors v) = (f.val v : ℝ)) →
    let A (c : FractionalColoring (G.induce S)) := volume.real (⋃ v : (Sᶜ : Set V), AvailablePalette c v.val)
    let B (c : FractionalColoring (G.induce S)) := ∑ v : (Sᶜ : Set V), volume.real (AvailablePalette c v.val)
    A θ ≤ A φ ∧ (A θ = A φ → B θ ≤ B φ)
