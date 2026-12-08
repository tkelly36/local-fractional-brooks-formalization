import Tablet.Preamble

-- [TABLET NODE: SinkCliqueArithmetic]
theorem SinkCliqueArithmetic (δ d p q : ℕ) (hδ : 2 ≤ δ) (hd : δ ≤ d)
    (hp : d ≤ p) (hq : d ≤ q) :
    0 ≤ (3 / 2 : ℚ) / ((d : ℚ) + 1 / 2) - 1 / ((p : ℚ) + 1 / 2) - 1 / ((q : ℚ) + 1 / 2) +
      (1 / 2) / max ((p : ℚ) + q - d - 1 / 2) ((δ : ℚ) + 1 / 2) := by
-- BODY
  sorry
