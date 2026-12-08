import Tablet.Preamble

-- [TABLET NODE: FinishingInequality]
theorem FinishingInequality (δ ℓ k x d : ℕ) (hδ : 3 ≤ δ) (hℓ : 2 ≤ ℓ)
    (hk : δ + 1 ≤ 2 * k) (hsum : k + ℓ ≤ δ + 1)
    (hx : 1 ≤ x) (hxℓ : x ≤ ℓ) (hxk : x ≤ k - 1) (hd : δ + 1 ≤ d) :
    let a : ℚ := (δ : ℚ) + 1 / 2
    let t : ℚ := (d : ℚ) + 1 / 2
    ((x : ℚ) * (t - k) + (k : ℚ) / 2) / (k * t * ((d : ℚ) + 1 - x)) ≤
      (x : ℚ) / (ℓ * (k : ℚ)) * (((ℓ : ℚ) + 1 / 2) / (a + 1) - k / ((a + 1) * a)) := by
-- BODY
  sorry
