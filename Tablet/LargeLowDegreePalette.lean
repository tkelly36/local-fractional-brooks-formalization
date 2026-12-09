import Tablet.Preamble

-- [TABLET NODE: LargeLowDegreePalette]
theorem LargeLowDegreePalette (δ n m d : ℕ) (hm : δ ≤ m) (_hmn : m + 1 ≤ n)
    (hn : δ + 2 ≤ n) (hnd : n ≤ d) (hd : d ≤ 2 * δ) :
    (0 : ℚ) ≤ 1 - ((n : ℚ) - m - 1) / ((n : ℚ) + 1 / 2) -
      ((d : ℚ) + 1 - n) / ((δ : ℚ) + 1 / 2) - 1 / ((d : ℚ) + 1 / 2) := by
-- BODY
  let t : ℚ := δ
  let N : ℚ := n
  let D : ℚ := d
  let a := t + 1 / 2
  let n₀ := t + 2
  let d₀ := 2 * t
  have ht : (2 : ℚ) ≤ t := by dsimp [t]; exact_mod_cast (show 2 ≤ δ by omega)
  have hN : n₀ ≤ N := by dsimp [n₀, t, N]; exact_mod_cast hn
  have hD : N ≤ D := by dsimp [N, D]; exact_mod_cast hnd
  have hmax : D ≤ d₀ := by dsimp [D, d₀, t]; exact_mod_cast hd
  have ha : 0 < a := by dsimp [a]; linarith only [ht]
  have hp : 0 < n₀ + 1/2 := by dsimp [n₀]; linarith only [ht]
  have hq : 0 < N + 1/2 := by linarith only [hp, hN]
  have hr : 0 < D + 1/2 := by linarith only [hq, hD]
  have hs : 0 < d₀ + 1/2 := by linarith only [hr, hmax]
  let Q (k z : ℚ) := 1 - (k-t-1)/(k+1/2) - (z+1-k)/a - 1/(z+1/2)
  have base : 0 ≤ Q n₀ d₀ := by
    have eq : Q n₀ d₀ = (15*t/4 + 3/8) / (a * (n₀+1/2) * (d₀+1/2)) := by
      dsimp only [Q]
      set p := n₀+1/2
      set s := d₀+1/2
      field_simp [ha.ne', hp.ne', hs.ne']
      dsimp only [p, s, a, n₀, d₀]
      ring
    rw [eq]
    exact div_nonneg (by linarith only [ht]) (mul_pos (mul_pos ha hp) hs).le
  have dstep : Q n₀ d₀ ≤ Q n₀ D := by
    have prod : a ≤ (D+1/2)*(d₀+1/2) := by
      calc
        a ≤ D+1/2 := by dsimp only [a, n₀] at hN ⊢; linarith only [hN, hD]
        _ = (D+1/2)*1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [d₀]; linarith only [ht]) hr.le
    have inv := one_div_le_one_div_of_le ha prod
    have eq : Q n₀ D - Q n₀ d₀ =
        (d₀-D) * (1/a - 1/((D+1/2)*(d₀+1/2))) := by
      dsimp only [Q]
      set p := n₀+1/2
      set r := D+1/2
      set s := d₀+1/2
      field_simp [ha.ne', hp.ne', hr.ne', hs.ne']
      dsimp only [p, r, s]
      ring
    exact sub_nonneg.mp (eq ▸ mul_nonneg (sub_nonneg.mpr hmax) (sub_nonneg.mpr inv))
  have nstep : Q n₀ D ≤ Q N D := by
    have prod : (t+3/2)*a ≤ 1*((N+1/2)*(n₀+1/2)) := by
      rw [one_mul]
      apply mul_le_mul _ _ ha.le hq.le
      · dsimp only [n₀] at hN; linarith only [hN]
      · dsimp [a, n₀]; linarith
    have cmp := (div_le_div_iff₀ (mul_pos hq hp) ha).mpr prod
    have eq : Q N D - Q n₀ D =
        (N-n₀) * (1/a - (t+3/2)/((N+1/2)*(n₀+1/2))) := by
      dsimp only [Q]
      set p := n₀+1/2
      set q := N+1/2
      set r := D+1/2
      field_simp [ha.ne', hp.ne', hq.ne', hr.ne']
      dsimp only [p, q, r]
      ring
    exact sub_nonneg.mp (eq ▸ mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr cmp))
  have mass : (N-(m : ℚ)-1)/(N+1/2) ≤ (N-t-1)/(N+1/2) := by
    apply div_le_div_of_nonneg_right _ hq.le
    have htm : t ≤ (m : ℚ) := by dsimp [t]; exact_mod_cast hm
    linarith only [htm]
  change 0 ≤ 1 - (N-m-1)/(N+1/2) - (D+1-N)/a - 1/(D+1/2)
  have bound := base.trans (dstep.trans nstep)
  dsimp only [Q] at bound
  linarith only [mass, bound]
