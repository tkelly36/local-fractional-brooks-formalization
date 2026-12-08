import Tablet.Preamble

-- [TABLET NODE: PaletteCell]
def PaletteCell {V : Type*} (P : V → Set ℝ) (R : Finset V) : Set ℝ :=
-- BODY
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ v, v ∈ R ↔ x ∈ P v}
