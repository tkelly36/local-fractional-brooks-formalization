import Tablet.BaseCliqueThroughVertex
import Tablet.MeasurableHall

open MeasureTheory
open scoped Classical

-- [TABLET NODE: BaseCliqueListDeficit]
theorem BaseCliqueListDeficit {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) (φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hφ : ∀ u, volume.real (φ.colors u) = (f.val u.val : ℝ)) :
    (∀ v ∈ K, ((K.card : ℝ) + 1 / 2) / ((G.minDegree : ℝ) + 3 / 2) ≤
      volume.real (AvailablePalette φ v)) ∧
    volume.real (⋃ v ∈ (K : Set V), AvailablePalette φ v) <
      (K.card : ℝ) / ((G.minDegree : ℝ) + 1 / 2) := by
-- BODY
  sorry
