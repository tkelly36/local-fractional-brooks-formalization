import Tablet.SinkCliqueArithmetic
import Tablet.NoSimplicialVertex
import Tablet.MeasurableHall

open MeasureTheory
open scoped Classical

-- [TABLET NODE: SinkCliqueOverlap]
theorem SinkCliqueOverlap {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    (K : Finset V) (hK : G.IsClique (K : Set V)) (d : ℕ)
    (hd : ∀ v ∈ K, G.degree v = d)
    (hnb : ∀ v ∈ K, ∀ w, G.Adj v w → w ∉ K → d ≤ G.degree w)
    (u w : V) (hne : u ≠ w) (hnad : ¬ G.Adj u w)
    (hu : ∀ v ∈ K, G.Adj u v) (hw : ∀ v ∈ K, G.Adj w v)
    (φ : FractionalColoring (G.induce (↑(insert u (insert w K)) : Set V)ᶜ))
    (hφ : ∀ v, volume.real (φ.colors v) = (f.val v.val : ℝ))
    (hLu : (f.val u : ℝ) ≤ volume.real (AvailablePalette φ u))
    (hLw : (f.val w : ℝ) ≤ volume.real (AvailablePalette φ w)) :
    volume.real (AvailablePalette φ u ∩ AvailablePalette φ w) <
      (1 / 2 : ℝ) / max ((G.degree u : ℝ) + G.degree w - d - 1 / 2) ((G.minDegree : ℝ) + 1 / 2) := by
-- BODY
  sorry
