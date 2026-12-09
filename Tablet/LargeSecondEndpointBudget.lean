import Tablet.Preamble

-- [TABLET NODE: LargeSecondEndpointBudget]
theorem LargeSecondEndpointBudget (δ n m d : ℕ) (hδ : 2 ≤ δ) (hm : δ ≤ m)
    (hmn : m + 2 ≤ n) (hnd : n ≤ d) (hd : d ≤ 2 * δ)
    (hcase : δ + 3 ≤ n ∨ d < 2 * δ) :
    (0 : ℚ) ≤ 1 - ((n : ℚ) - m - 2) / ((n : ℚ) + 1 / 2) -
      ((d : ℚ) + 2 - n) / ((δ : ℚ) + 1 / 2) - 1 / ((d : ℚ) + 1 / 2) := by
-- BODY
  let t : ℚ := δ
  let N : ℚ := n
  let D : ℚ := d
  let a := t + 1/2
  let Q (k z : ℚ) := 1 - (k-t-2)/(k+1/2) - (z+2-k)/a - 1/(z+1/2)
  have ht : 2 ≤ t := by dsimp [t]; exact_mod_cast hδ
  have hm' : t ≤ (m : ℚ) := by dsimp [t]; exact_mod_cast hm
  have hN : t + 2 ≤ N := by dsimp [t,N]; exact_mod_cast (show δ + 2 ≤ n by omega)
  have hD : N ≤ D := by dsimp [N,D]; exact_mod_cast hnd
  have ha : 0 < a := by dsimp [a]; linarith only [ht]
  have hq : 0 < N+1/2 := by linarith only [ht, hN]
  have hr : 0 < D+1/2 := by linarith only [hq, hD]
  have compare (k z : ℚ) (hk : t+2 ≤ k) (hkN : k ≤ N) (hz : D ≤ z) :
      Q k z ≤ Q N D := by
    have hp : 0 < k+1/2 := by linarith only [ht, hk]
    have hs : 0 < z+1/2 := by linarith only [hr, hz]
    have prod : a ≤ (D+1/2)*(z+1/2) := by
      calc
        a ≤ D+1/2 := by dsimp only [a]; linarith only [hN, hD]
        _ = (D+1/2)*1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ht,hN,hD,hz]) hr.le
    have inv := one_div_le_one_div_of_le ha prod
    have dz : Q k D - Q k z =
        (z-D)*(1/a - 1/((D+1/2)*(z+1/2))) := by
      dsimp only [Q]
      set p := k+1/2
      set r := D+1/2
      set s := z+1/2
      field_simp [ha.ne', hp.ne', hr.ne', hs.ne']
      dsimp only [p,r,s]
      ring
    have dstep := sub_nonneg.mp (dz ▸ mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr inv))
    have np : (t+5/2)*a ≤ 1*((N+1/2)*(k+1/2)) := by
      rw [one_mul]
      apply mul_le_mul _ _ ha.le hq.le
      · linarith only [hN]
      · dsimp only [a]; linarith only [hk]
    have cmp := (div_le_div_iff₀ (mul_pos hq hp) ha).mpr np
    have nk : Q N D - Q k D =
        (N-k)*(1/a - (t+5/2)/((N+1/2)*(k+1/2))) := by
      dsimp only [Q]
      set p := k+1/2
      set q := N+1/2
      set r := D+1/2
      field_simp [ha.ne', hp.ne', hq.ne', hr.ne']
      dsimp only [a,p,q,r]
      ring
    exact dstep.trans (sub_nonneg.mp (nk ▸ mul_nonneg (sub_nonneg.mpr hkN) (sub_nonneg.mpr cmp)))
  have bound : 0 ≤ Q N D := by
    rcases hcase with big | small
    · apply le_trans _ (compare (t+3) (2*t) (by linarith) (by dsimp [t,N]; exact_mod_cast big)
        (by dsimp [D,t]; exact_mod_cast hd))
      have hp : 0 < t+3+1/2 := by linarith only [ht]
      have hs : 0 < 2*t+1/2 := by linarith only [ht]
      dsimp only [Q]
      set p := t+3+1/2
      set s := 2*t+1/2
      field_simp [ha, hp, hs]
      dsimp only [a,p,s]
      nlinarith only [ht]
    · apply le_trans _ (compare (t+2) (2*t-1) le_rfl hN (by
        have e : D+1 ≤ 2*t := by dsimp [D,t]; exact_mod_cast (show d+1 ≤ 2*δ by omega)
        linarith only [e]))
      have hs : 0 < 2*t-1+1/2 := by linarith only [ht]
      dsimp only [Q]
      rw [show t+2-t-2 = 0 by ring, zero_div, sub_zero]
      set s := 2*t-1+1/2
      field_simp [ha, hs]
      dsimp only [a,s]
      nlinarith only [ht]
  have mass := div_le_div_of_nonneg_right
    (show N-(m : ℚ)-2 ≤ N-t-2 by linarith only [hm']) hq.le
  change 0 ≤ 1 - (N-m-2)/(N+1/2) - (D+2-N)/a - 1/(D+1/2)
  dsimp only [Q] at bound
  linarith only [mass, bound]
