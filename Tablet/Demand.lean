import Tablet.Preamble

-- [TABLET NODE: Demand]
abbrev Demand (V : Type*) :=
-- BODY
  { f : V → ℚ // ∀ v, f v ∈ Set.Icc 0 1 }
