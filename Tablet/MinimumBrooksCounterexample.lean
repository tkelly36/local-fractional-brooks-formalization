import Tablet.AdmissibleBrooksDemand
import Tablet.FractionalColoring

open MeasureTheory

universe u

-- [TABLET NODE: MinimumBrooksCounterexample]
structure MinimumBrooksCounterexample {V : Type u} [Fintype V]
    (G : SimpleGraph V) (f : Demand V) : Prop where
-- BODY
  admissible : AdmissibleBrooksDemand G f
  uncolorable : ¬ ∃ φ : FractionalColoring G, ∀ v, (f.val v : ℝ) ≤ volume.real (φ.colors v)
  smaller : ∀ {W : Type u} [Fintype W], Fintype.card W < Fintype.card V →
    ∀ (H : SimpleGraph W) (g : Demand W), AdmissibleBrooksDemand H g →
      ∃ φ : FractionalColoring H, ∀ w, (g.val w : ℝ) ≤ volume.real (φ.colors w)
