import Tablet.Preamble

-- [TABLET NODE: SmallLowDegreePalette]
theorem SmallLowDegreePalette (δ n m d : ℕ) (hδ : 2 ≤ δ)
    (hn : δ + 1 ≤ n) (hm : n ≤ 2 * m) (hm' : m ≤ δ - 1) (hd : δ + 1 ≤ d)
    (hbound : (d : ℚ) ≤ ((n : ℚ) + 1 / 2) /
      (3 / 2 - (m : ℚ) / ((n : ℚ) - 1 / 2)) - 1 / 2) :
    (1 : ℚ) - ((d : ℚ) - m) / ((δ : ℚ) + 1 / 2) - 1 / ((d : ℚ) + 1 / 2) ≥ 0 := by
-- BODY
  sorry
