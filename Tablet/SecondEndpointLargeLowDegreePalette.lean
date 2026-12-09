import Tablet.LargeLowDegreePalette

-- [TABLET NODE: SecondEndpointLargeLowDegreePalette]
theorem SecondEndpointLargeLowDegreePalette (δ n m d : ℕ) (hm : δ ≤ m) (hmn : m + 2 ≤ n)
    (hn : δ + 1 ≤ n) (hnd : n ≤ d) (hd : d ≤ 2 * δ) (h : δ + 3 ≤ n ∨ d < 2 * δ) :
    (0 : ℚ) ≤ 1 - ((n : ℚ) - m - 2) / ((n : ℚ) + 1 / 2) -
      ((d : ℚ) + 2 - n) / ((δ : ℚ) + 1 / 2) - 1 / ((d : ℚ) + 1 / 2) := by
-- BODY
  rcases h with hsize | hdegree
  · have bound := LargeLowDegreePalette δ (n - 1) m d hm (by omega) (by omega) (by omega) hd
    have hn₁ : 1 ≤ n := (Nat.le_add_left 1 δ).trans hn
    rw [Nat.cast_sub hn₁, Nat.cast_one] at bound
    rw [show (n : ℚ) - 1 - m - 1 = n - (m : ℚ) - 2 by ring,
      show (d : ℚ) + 1 - (n - 1 : ℚ) = d + 2 - (n : ℚ) by ring] at bound
    have hmn' : (m : ℚ) + 2 ≤ n := by exact_mod_cast hmn
    have hn₁' : (1 : ℚ) ≤ n := by exact_mod_cast hn₁
    have cmp := div_le_div_of_nonneg_left (show 0 ≤ (n : ℚ) - m - 2 by linarith only [hmn'])
      (show 0 < (n : ℚ) - 1 + 1/2 by linarith only [hn₁'])
      (show (n : ℚ) - 1 + 1/2 ≤ n + 1/2 by linarith only)
    linarith only [bound, cmp]
  · have bound := LargeLowDegreePalette δ n m (d + 1) hm (by omega) (by omega) (by omega) (by omega)
    simp only [Nat.cast_add, Nat.cast_one] at bound
    rw [show (d : ℚ) + 1 + 1 = d + 2 by ring,
      show ((n : ℚ) - m - 1) / (n + 1/2 : ℚ) =
        ((n : ℚ) - m - 2) / (n + 1/2 : ℚ) + 1 / (n + 1/2 : ℚ) by
          rw [← add_div]; congr 1; ring] at bound
    have hnd' : (n : ℚ) ≤ d := by exact_mod_cast hnd
    have cmp := one_div_le_one_div_of_le (show 0 < (n : ℚ) + 1/2 by positivity)
      (add_le_add hnd' le_rfl)
    have extra : (0 : ℚ) ≤ 1 / ((d : ℚ) + 1 + 1/2) := by positivity
    linarith only [bound, cmp, extra]
