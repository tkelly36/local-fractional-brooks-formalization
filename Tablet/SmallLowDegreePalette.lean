import Tablet.Preamble

-- [TABLET NODE: SmallLowDegreePalette]
theorem SmallLowDegreePalette (δ n m d : ℕ) (hδ : 2 ≤ δ)
    (hn : δ + 1 ≤ n) (hm : n ≤ 2 * m) (hm' : m ≤ δ - 1) (hd : δ + 1 ≤ d)
    (hbound : (d : ℚ) ≤ ((n : ℚ) + 1 / 2) /
      (3 / 2 - (m : ℚ) / ((n : ℚ) - 1 / 2)) - 1 / 2) :
    (1 : ℚ) - ((d : ℚ) - m) / ((δ : ℚ) + 1 / 2) - 1 / ((d : ℚ) + 1 / 2) ≥ 0 := by
-- BODY
  have hδ3 : 3 ≤ δ := by omega
  have hm2 : 2 ≤ m := by omega
  let D : ℚ := δ
  let N : ℚ := n
  let M : ℚ := m
  have hD : 3 ≤ D := by dsimp [D]; exact_mod_cast hδ3
  have hM : 2 ≤ M := by dsimp [M]; exact_mod_cast hm2
  have hDN : D + 1 ≤ N := by dsimp [D, N]; exact_mod_cast hn
  have hNM : N ≤ 2 * M := by dsimp [N, M]; exact_mod_cast hm
  have hMD : M + 1 ≤ D := by
    dsimp [M, D]
    exact_mod_cast (show m + 1 ≤ δ by omega)

  -- Interpolate a quadratic with leading coefficient -8 between positive endpoints.
  have interpolate (Q : ℚ → ℚ) (b c L z R : ℚ)
      (hQ : ∀ x, Q x = -8 * x^2 + b*x + c)
      (hLz : L ≤ z) (hzR : z ≤ R) (hL : 0 < Q L) (hR : 0 < Q R) : 0 < Q z := by
    rcases eq_or_lt_of_le hLz with rfl | hLz
    · exact hL
    have hw := sub_pos.mpr (lt_of_lt_of_le hLz hzR)
    apply (mul_pos_iff_of_pos_left hw).mp
    have hid : (R-L)*Q z = (R-z)*Q L + (z-L)*Q R + 8*(R-L)*(z-L)*(R-z) := by
      rw [hQ, hQ, hQ]
      ring
    rw [hid]
    have hz := sub_nonneg.mpr hzR
    have hl := sub_pos.mpr hLz
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg hz hL.le) (mul_pos hl hR))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw.le) hl.le) hz)

  let P (x y : ℚ) := (2*D+2*y+1)*(6*x-3-4*y) - 2*(2*x+1)*(2*x-1)
  have ha : 0 ≤ D-3 := sub_nonneg.mpr hD
  have hleft : 0 < P (D+1) ((D+1)/2) := by
    have e : P (D+1) ((D+1)/2) = 4*(D-3)^2 + 19*(D-3) + 17 := by dsimp [P]; ring
    rw [e]
    positivity
  have hright : 0 < P (D+1) (D-1) := by
    have e : P (D+1) (D-1) = 10*(D-3) + 17 := by dsimp [P]; ring
    rw [e]
    positivity
  have hlow : 0 < P (D+1) M := by
    apply interpolate (P (D+1)) (4*D+2) (P (D+1) 0) ((D+1)/2) M (D-1)
    · intro x; dsimp [P]; ring
    · linarith only [hDN, hNM]
    · linarith only [hMD]
    · exact hleft
    · exact hright
  have hhigh : 0 < P (2*M) M := by
    have hb : 0 ≤ M-2 := sub_nonneg.mpr hM
    have hc : 0 ≤ D-M-1 := by linarith only [hMD]
    have e : P (2*M) M = 17 + 12*(M-2) + 26*(D-M-1) + 16*(M-2)*(D-M-1) := by
      dsimp [P]; ring
    rw [e]
    positivity
  have hP : 0 < P N M := by
    apply interpolate (fun x => P x M) (6*(2*D+2*M+1)) (P 0 M) (D+1) N (2*M)
    · intro x; dsimp [P]; ring
    · exact hDN
    · exact hNM
    · exact hlow
    · exact hhigh

  -- Undo the denominator clearing in P and use integrality to gain one full unit.
  have hnpos : 0 < N-1/2 := by linarith only [hD, hDN]
  have hratio : M / (N-1/2) < 1 := by
    apply (div_lt_iff₀ hnpos).2
    linarith only [hMD, hDN]
  have hden : 0 < 3/2 - M/(N-1/2) := by linarith only [hratio]
  have hstrict : (N+1/2) / (3/2 - M/(N-1/2)) < D+M+1/2 := by
    apply (div_lt_iff₀ hden).2
    apply (mul_lt_mul_iff_left₀ hnpos).mp
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hnpos.ne']
    dsimp only [P] at hP
    linarith only [hP]
  change (d : ℚ) ≤ (N+1/2) / (3/2 - M/(N-1/2)) - 1/2 at hbound
  have hdlt : (d : ℚ) < D + M := by linarith only [hstrict, hbound]
  dsimp only [D, M] at hdlt
  have hdNat : d < δ + m := by exact_mod_cast hdlt
  have hstep : (d : ℚ) + 1 ≤ D + M := by
    dsimp only [D, M]
    exact_mod_cast (show d + 1 ≤ δ + m by omega)
  have hdD : D ≤ (d : ℚ) := by dsimp [D]; exact_mod_cast (show δ ≤ d by omega)
  have hpos : 0 < D+1/2 := by linarith only [hD]
  have hinv : 1 / ((d : ℚ)+1/2) ≤ 1 / (D+1/2) :=
    one_div_le_one_div_of_le hpos (add_le_add hdD le_rfl)
  have hsum : ((d : ℚ)-M) / (D+1/2) + 1 / (D+1/2) ≤ 1 := by
    rw [← add_div, div_le_iff₀ hpos]
    linarith only [hstep]
  change 0 ≤ 1 - ((d : ℚ)-M) / (D+1/2) - 1 / ((d : ℚ)+1/2)
  linarith only [hsum, hinv]
