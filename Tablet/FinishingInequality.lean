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
  let D : ℚ := δ
  let L : ℚ := ℓ
  let K : ℚ := k
  let X : ℚ := x
  let T := D + 3 / 2
  let t := (d : ℚ) + 1 / 2
  let r := K / (T - 1)
  let c := L + 1 / 2 - r
  have hD : 3 ≤ D := by dsimp only [D]; exact_mod_cast hδ
  have hL : 2 ≤ L := by dsimp only [L]; exact_mod_cast hℓ
  have hK : 2 ≤ K := by dsimp only [K]; exact_mod_cast (show 2 ≤ k by omega)
  have hX : 1 ≤ X := by dsimp only [X]; exact_mod_cast hx
  have hXL : X ≤ L := by dsimp only [X, L]; exact_mod_cast hxℓ
  have hXK : X + 1 ≤ K := by dsimp only [X, K]; exact_mod_cast (show x + 1 ≤ k by omega)
  have hsum' : K + L ≤ D + 1 := by dsimp only [K, L, D]; exact_mod_cast hsum
  have htT : T ≤ t := by
    have h : D + 1 ≤ (d : ℚ) := by dsimp only [D]; exact_mod_cast hd
    dsimp only [T, t]
    linarith only [h]
  have hTL : L < T := by dsimp only [T]; linarith only [hsum', hK]
  have hT : 0 < T := by linarith only [hTL, hL]
  have hA : 0 < T - 1 := by linarith only [hTL, hL]
  have hr : r * (T - 1) = K := div_mul_cancel₀ _ hA.ne'
  have hrD : r * (D + 3 / 2 - 1) = K := hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith only [hK]) hA.le
  have hr1 : r ≤ 1 := by
    apply (div_le_iff₀ hA).2
    dsimp only [T]
    linarith only [hsum', hL]
  have hc : 0 < c := by dsimp only [c]; linarith only [hL, hr1]
  let Φ := fun s : ℚ => c * X * s * (s + 1 / 2 - X) - L * T * (X * (s - K) + K / 2)
  let Ψ := fun y : ℚ => c * y * (D + 2 - y) - L * y * (T - K) - L * K / 2

  -- Clear the positive factor T - 1 in the lower bound for c.
  have hcA : (L - 1 / 2) * T ≤ c * (T - 1) := by
    dsimp only [c, T]
    linarith only [hrD, hsum']
  have hB : 0 ≤ 2 * T + 1 / 2 - L := by linarith only [hTL, hT]
  have hbracket : L * T ≤ c * (t + T + 1 / 2 - X) := by
    have hinner : L * (T - 1) ≤ (L - 1 / 2) * (2 * T + 1 / 2 - L) := by
      linarith only [mul_nonneg (show 0 ≤ L - 1 by linarith only [hL])
        (show 0 ≤ T + 1 - L by linarith only [hTL])]
    calc
      L * T ≤ c * (2 * T + 1 / 2 - L) := by
        apply le_of_mul_le_mul_right (a := T - 1) _ hA
        linarith only [mul_le_mul_of_nonneg_right hinner hT.le,
          mul_le_mul_of_nonneg_right hcA hB]
      _ ≤ c * (t + T + 1 / 2 - X) :=
        mul_le_mul_of_nonneg_left (by linarith only [htT, hXL]) hc.le
  have hΦdiff : Φ t - Φ T =
      X * (t - T) * (c * (t + T + 1 / 2 - X) - L * T) := by dsimp only [Φ]; ring
  have hmono : Φ T ≤ Φ t := by
    apply sub_nonneg.mp
    rw [hΦdiff]
    exact mul_nonneg (mul_nonneg (by linarith only [hX]) (sub_nonneg.mpr htT))
      (sub_nonneg.mpr hbracket)

  have hfirst : 0 ≤ Ψ 1 := by
    have hid : Ψ 1 = (D + 1) / 2 + L * (K - 1) / 2 - K - r / 2 := by
      dsimp only [Ψ, c, T]
      linear_combination -hrD
    rw [hid]
    linarith only [hr1, hD, mul_nonneg (show 0 ≤ L - 2 by linarith only [hL])
      (show 0 ≤ K - 1 by linarith only [hK])]
  let m := min L (K - 1)
  have hXm : X ≤ m := le_min hXL (by linarith only [hXK])
  have hlast : 0 ≤ Ψ m := by
    by_cases he : ℓ ≤ k - 1
    · have hLK : L + 1 ≤ K := by dsimp only [L, K]; exact_mod_cast (show ℓ + 1 ≤ k by omega)
      have hm : m = L := min_eq_left (by linarith only [hLK])
      have hid : Ψ L = L * ((L - 3 / 2) * (K + r) + D / 2 + 1 - L ^ 2) := by
        dsimp only [Ψ, c, T]
        linear_combination -L * hrD
      rw [hm, hid]
      apply mul_nonneg (by linarith only [hL])
      have hp := mul_le_mul_of_nonneg_left
        (show L + 1 ≤ K + r by linarith only [hLK, hr0])
        (show 0 ≤ L - 3 / 2 by linarith only [hL])
      linarith only [hp, hLK, hsum', hL]
    · have heq : k = ℓ := by omega
      have htwice : δ + 1 = 2 * k := by omega
      have heL : L = K := by dsimp only [L, K]; exact_mod_cast heq.symm
      have heD : D + 1 = 2 * K := by dsimp only [D, K]; exact_mod_cast htwice
      have heK : K = (D + 1) / 2 := by linarith only [heD]
      have hm : m = K - 1 := min_eq_right (by linarith only [heL])
      have hden : 0 < 2 * D + 1 := by linarith only [hD]
      have hrE : (2 * r - 1) * (2 * D + 1) = 1 := by
        linear_combination 4 * hrD - 2 * heD
      have hquot : (D + 5) / (2 * D + 1) = (D + 5) * (2 * r - 1) := by
        apply (div_eq_iff hden.ne').2
        linear_combination -(D + 5) * hrE
      have hid : 8 * Ψ (K - 1) = 2 * (D + 1) * (D - 2)
          - (D - 1) * ((D + 5) / (2 * D + 1)) := by
        dsimp only [Ψ, c, T]
        rw [hquot, heL, heK]
        ring
      have hratio : (D + 5) / (2 * D + 1) ≤ 2 := (div_le_iff₀ hden).2 (by linarith only [hD])
      rw [hm]
      linarith only [hid, mul_le_mul_of_nonneg_left hratio (show 0 ≤ D - 1 by linarith only [hD]),
        mul_nonneg (show 0 ≤ D + 1 by linarith only [hD]) (show 0 ≤ D - 3 by linarith only [hD])]

  -- Interpolate between the endpoints, including the degenerate interval.
  have hΨ : 0 ≤ Ψ X := by
    rcases eq_or_lt_of_le (hX.trans hXm) with he | hlt
    · have heX : X = 1 := by linarith only [hX, he, hXm]
      simpa only [heX] using hfirst
    · have hid : (m - 1) * Ψ X = (m - X) * Ψ 1 + (X - 1) * Ψ m
          + c * (m - 1) * (X - 1) * (m - X) := by dsimp only [Ψ]; ring
      have hmpos : 0 < m - 1 := sub_pos.mpr hlt
      have hn : 0 ≤ (m - 1) * Ψ X := by
        rw [hid]
        exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hXm) hfirst)
          (mul_nonneg (sub_nonneg.mpr hX) hlast))
          (mul_nonneg (mul_nonneg (mul_nonneg hc.le hmpos.le) (sub_nonneg.mpr hX))
            (sub_nonneg.mpr hXm))
      exact nonneg_of_mul_nonneg_right hn hmpos
  have hΦT : Φ T = T * Ψ X := by dsimp only [Φ, Ψ, T]; ring
  have hΦ : 0 ≤ Φ t := calc
    0 ≤ T * Ψ X := mul_nonneg hT.le hΨ
    _ = Φ T := hΦT.symm
    _ ≤ Φ t := hmono
  change (X * (t - K) + K / 2) / (K * t * ((d : ℚ) + 1 - X)) ≤
    X / (L * K) * ((L + 1 / 2) / (D + 1 / 2 + 1) - K / ((D + 1 / 2 + 1) * (D + 1 / 2)))
  rw [show D + 1 / 2 + 1 = T by dsimp only [T]; ring,
    show D + 1 / 2 = T - 1 by dsimp only [T]; ring,
    show (d : ℚ) + 1 - X = t + 1 / 2 - X by dsimp only [t]; ring]
  have hR : (L + 1 / 2) / T - K / (T * (T - 1)) = c / T := by
    dsimp only [c, r]
    field_simp [hA.ne', hT.ne']
  have hkpos : 0 < K := by linarith only [hK]
  have hlpos : 0 < L := by linarith only [hL]
  have htpos : 0 < t := hT.trans_le htT
  have hdx : 0 < t + 1 / 2 - X := by linarith only [htT, hTL, hXL]
  rw [hR, div_mul_div_comm, div_le_div_iff₀ (mul_pos (mul_pos hkpos htpos) hdx)
    (mul_pos (mul_pos hlpos hkpos) hT)]
  dsimp only [Φ] at hΦ
  linarith only [mul_nonneg hkpos.le hΦ]
