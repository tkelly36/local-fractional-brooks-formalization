import Tablet.Preamble

-- [TABLET NODE: SinkCliqueArithmetic]
theorem SinkCliqueArithmetic (δ d p q : ℕ) (hδ : 2 ≤ δ) (hd : δ ≤ d)
    (hp : d ≤ p) (hq : d ≤ q) :
    0 ≤ (3 / 2 : ℚ) / ((d : ℚ) + 1 / 2) - 1 / ((p : ℚ) + 1 / 2) - 1 / ((q : ℚ) + 1 / 2) +
      (1 / 2) / max ((p : ℚ) + q - d - 1 / 2) ((δ : ℚ) + 1 / 2) := by
-- BODY
  have hδ' : (2 : ℚ) ≤ δ := by exact_mod_cast hδ
  have hd' : (δ : ℚ) ≤ d := by exact_mod_cast hd
  have hp' : (d : ℚ) ≤ p := by exact_mod_cast hp
  have hq' : (d : ℚ) ≤ q := by exact_mod_cast hq
  let D : ℚ := (d : ℚ) + 1 / 2
  let s : ℚ := (p : ℚ) - d
  let t : ℚ := (q : ℚ) - d
  let B : ℚ := D + s + t
  have hs : 0 ≤ s := sub_nonneg.mpr hp'
  have ht : 0 ≤ t := sub_nonneg.mpr hq'
  have hδD : (δ : ℚ) + 1 / 2 ≤ D := add_le_add hd' le_rfl
  have hδpos : 0 < (δ : ℚ) + 1 / 2 := by linarith only [hδ']
  have hD : 0 < D := hδpos.trans_le hδD
  have hDB : D ≤ B := by dsimp only [B]; linarith only [hs, ht]
  have hB : 0 < B := hD.trans_le hDB
  have hDs : 0 < D + s := add_pos_of_pos_of_nonneg hD hs
  have hDt : 0 < D + t := add_pos_of_pos_of_nonneg hD ht
  have hprod : D * B ≤ (D + s) * (D + t) := by
    calc
      D * B ≤ D * B + s * t := le_add_of_nonneg_right (mul_nonneg hs ht)
      _ = (D + s) * (D + t) := by dsimp only [B]; ring
  have hnum : (D + t) + (D + s) = D + B := by dsimp only [B]; ring
  have hendpoints : 1 / (D + s) + 1 / (D + t) ≤ 1 / D + 1 / B := by
    calc
      1 / (D + s) + 1 / (D + t) = (D + B) / ((D + s) * (D + t)) := by
        rw [div_add_div 1 1 hDs.ne' hDt.ne', one_mul, mul_one, hnum]
      _ ≤ (D + B) / (D * B) :=
        div_le_div_of_nonneg_left (add_nonneg hD.le hB.le) (mul_pos hD hB) hprod
      _ = 1 / D + 1 / B := by
        rw [div_add_div 1 1 hD.ne' hB.ne', one_mul, mul_one, add_comm B D]
  let M : ℚ := max (B - 1) ((δ : ℚ) + 1 / 2)
  have hM : 0 < M := hδpos.trans_le (le_max_right _ _)
  have hMB : M ≤ B := max_le (sub_le_self _ zero_le_one) (hδD.trans hDB)
  have hDrecip : (1 / 2 : ℚ) / B ≤ (1 / 2) / D :=
    div_le_div_of_nonneg_left (by norm_num) hD hDB
  have hMrecip : (1 / 2 : ℚ) / B ≤ (1 / 2) / M :=
    div_le_div_of_nonneg_left (by norm_num) hM hMB
  have hpden : (p : ℚ) + 1 / 2 = D + s := by dsimp only [D, s]; ring
  have hqden : (q : ℚ) + 1 / 2 = D + t := by dsimp only [D, t]; ring
  have hmax : max ((p : ℚ) + q - d - 1 / 2) ((δ : ℚ) + 1 / 2) = M := by
    have heq : (p : ℚ) + q - d - 1 / 2 = B - 1 := by
      dsimp only [B, D, s, t]
      ring
    rw [heq]
  rw [hpden, hqden, hmax]
  change 0 ≤ (3 / 2 : ℚ) / D - 1 / (D + s) - 1 / (D + t) + (1 / 2) / M
  have hsplit : (3 / 2 : ℚ) / D = 1 / D + (1 / 2) / D := by ring
  have hhalf : (1 / 2 : ℚ) / B + (1 / 2) / B = 1 / B := by ring
  rw [hsplit]
  linarith only [hendpoints, hDrecip, hMrecip, hhalf]
