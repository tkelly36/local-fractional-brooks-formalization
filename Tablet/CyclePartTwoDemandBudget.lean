import Tablet.Preamble

-- [TABLET NODE: CyclePartTwoDemandBudget]
theorem CyclePartTwoDemandBudget {k l r n m d : ℕ} (endpointLow : Bool)
    (total : k + l + r + 1 = n) (mx : l + r + (if endpointLow then 1 else 0) = m)
    (lower : d + 1 ≤ n) (upper : n ≤ 2 * d + 1) (half : n ≤ 2 * m)
    (lbound : 2 * l ≤ d) (d2 : 2 ≤ d) (rpos : 0 < r) :
    (k : ℚ) / (n + 1 / 2 : ℚ) + (l : ℚ) / (n - 1 / 2 : ℚ) + 1 / (d + 1 / 2 : ℚ) ≤ 1 := by
-- BODY
  let a : ℚ := (d : ℚ) + 1 / 2
  let b : ℚ := (n : ℚ) + 1 / 2
  let c : ℚ := (n : ℚ) - 1 / 2
  have D : (2 : ℚ) ≤ d := by exact_mod_cast d2
  have Nlo : (d : ℚ) + 1 ≤ n := by exact_mod_cast lower
  have Nhi : (n : ℚ) ≤ 2 * d + 1 := by exact_mod_cast upper
  have Lhi : 2 * (l : ℚ) ≤ d := by exact_mod_cast lbound
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; linarith only [D, Nlo]
  have bc : b = c + 1 := by dsimp [b, c]; ring
  -- Scaling by b charges each low-degree vertex one extra 1/c.
  suffices scaled : (k : ℚ) + l + l / c + b / a ≤ b by
    change (k : ℚ) / b + l / c + 1 / a ≤ 1
    have expand : (l : ℚ) / c * b = l + l / c := by
      rw [bc, mul_add, div_mul_cancel₀ _ hc.ne', mul_one]
    calc
      _ = ((k : ℚ) + l + l / c + b / a) / b := by
        apply (eq_div_iff hb.ne').mpr
        rw [add_mul, add_mul, div_mul_cancel₀ _ hb.ne', expand]
        ring
      _ ≤ b / b := div_le_div_of_nonneg_right scaled hb.le
      _ = 1 := div_self hb.ne'
  have oneExtra : (l : ℚ) / c ≤ 1 := by
    apply (div_le_iff₀ hc).mpr
    dsimp only [c]
    linarith only [Lhi, Nlo, D]
  by_cases many : 2 ≤ r
  · have count : (k : ℚ) + l + 3 ≤ n := by
      exact_mod_cast (show k + l + 3 ≤ n by omega)
    have ratio : b / a ≤ 5 / 2 := by
      apply (div_le_iff₀ ha).mpr
      dsimp only [a, b]
      linarith only [Nhi, D]
    dsimp only [b] at ratio ⊢
    linarith only [count, oneExtra, ratio]
  have rone : r = 1 := by omega
  have count : (k : ℚ) + l + 2 = n := by
    exact_mod_cast (show k + l + 2 = n by omega)
  by_cases huX : endpointLow = true
  · suffices extra : (l : ℚ) / c + b / a ≤ 5 / 2 by
      dsimp only [b] at extra ⊢
      linarith only [count, extra]
    by_cases small : n ≤ 2 * d
    · have small' : (n : ℚ) ≤ 2 * d := by exact_mod_cast small
      have lowCost : (l : ℚ) / c ≤ 1 / 2 := by
        apply (div_le_iff₀ hc).mpr
        dsimp only [c]
        linarith only [Lhi, Nlo]
      have ratio : b / a ≤ 2 := by
        apply (div_le_iff₀ ha).mpr
        dsimp only [a, b]
        linarith only [small']
      linarith only [lowCost, ratio]
    · have big : (n : ℚ) = 2 * d + 1 := by
        exact_mod_cast (show n = 2 * d + 1 by omega)
      have lowCost : (l : ℚ) / c ≤ 1 / 4 := by
        apply (div_le_iff₀ hc).mpr
        dsimp only [c]
        linarith only [Lhi, big]
      have ratio : b / a ≤ 11 / 5 := by
        apply (div_le_iff₀ ha).mpr
        dsimp only [a, b]
        linarith only [big, D]
      linarith only [lowCost, ratio]
  · rw [if_neg huX] at mx
    have close : n ≤ d + 2 := by omega
    by_cases regular : n = d + 1 ∨ 4 ≤ d
    · have ratio : b / a ≤ 3 / 2 := by
        apply (div_le_iff₀ ha).mpr
        dsimp only [a, b]
        rcases regular with eq | large
        · have eq' : (n : ℚ) = d + 1 := by exact_mod_cast eq
          linarith only [eq', D]
        · have large' : (4 : ℚ) ≤ d := by exact_mod_cast large
          have close' : (n : ℚ) ≤ d + 2 := by exact_mod_cast close
          linarith only [large', close']
      dsimp only [b] at ratio ⊢
      linarith only [ratio, oneExtra, count]
    · have ex : d = 2 ∧ n = 4 ∧ m = 2 ∧ k = 1 ∧ l = 1 := by omega
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ex
      norm_num [a, b, c]
