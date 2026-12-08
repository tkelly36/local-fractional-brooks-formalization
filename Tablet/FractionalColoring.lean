import Tablet.Preamble

open MeasureTheory

-- [TABLET NODE: FractionalColoring]
structure FractionalColoring {V : Type*} (G : SimpleGraph V) where
-- BODY
  colors : V → Set ℝ
  in_unit : ∀ v, colors v ⊆ Set.Icc 0 1
  measurable : ∀ v, NullMeasurableSet (colors v) volume
  adj_disjoint : ∀ ⦃u v⦄, G.Adj u v → Disjoint (colors u) (colors v)
