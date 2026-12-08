import Tablet.AdmissibleBrooksDemand

open scoped BigOperators Classical

-- [TABLET NODE: OverweightSetDegreeBound]
theorem OverweightSetDegreeBound {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : AdmissibleBrooksDemand G f) (X Y : Finset V) (hYX : Y ⊆ X)
    (hmass : 1 < ∑ v ∈ X, f.val v) (hY : ∀ v ∈ Y, X.card - 1 ≤ G.degree v)
    (hX : ∀ v ∈ X, v ∉ Y → X.card ≤ G.degree v)
    (u : V) (hu : u ∈ X) (huY : u ∉ Y) :
    (G.degree u : ℚ) < ((X.card : ℚ) + 1 / 2) /
      (3 / 2 - (Y.card : ℚ) / ((X.card : ℚ) - 1 / 2)) - 1 / 2 := by
-- BODY
  classical
  let R := (X \ Y).erase u
  have hu' : u ∈ X \ Y := Finset.mem_sdiff.mpr ⟨hu, huY⟩
  have hcardNat : R.card + 1 + Y.card = X.card := by
    rw [Finset.card_erase_add_one hu', Finset.card_sdiff_add_card_eq_card hYX]
  let n : ℚ := X.card
  let m : ℚ := Y.card
  have hcard : (R.card : ℚ) + 1 + m = n := by
    dsimp [m, n]
    exact_mod_cast hcardNat
  have hr : 0 ≤ (R.card : ℚ) := by positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hmn : m + 1 ≤ n := by linarith
  have hn : 0 < n - 1 / 2 := by linarith
  have hn' : 0 < n + 1 / 2 := by linarith
  have hcapY : (∑ v ∈ Y, f.val v) ≤ m / (n - 1 / 2) := by
    calc
      (∑ v ∈ Y, f.val v) ≤ ∑ _v ∈ Y, 1 / (n - 1 / 2) := by
        refine Finset.sum_le_sum fun v hv => (h.1 v).trans (one_div_le_one_div_of_le hn ?_)
        have hdeg : X.card ≤ G.degree v + 1 := by
          have := hY v hv
          omega
        have hdeg' : n ≤ (G.degree v : ℚ) + 1 := by
          dsimp [n]
          exact_mod_cast hdeg
        linarith
      _ = m / (n - 1 / 2) := by simp [m, nsmul_eq_mul, div_eq_mul_inv]
  have hcapR : (∑ v ∈ R, f.val v) ≤ (R.card : ℚ) / (n + 1 / 2) := by
    calc
      (∑ v ∈ R, f.val v) ≤ ∑ _v ∈ R, 1 / (n + 1 / 2) := by
        refine Finset.sum_le_sum fun v hv => (h.1 v).trans (one_div_le_one_div_of_le hn' ?_)
        have hv' := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)
        have hdeg : n ≤ (G.degree v : ℚ) := by
          dsimp [n]
          exact_mod_cast hX v hv'.1 hv'.2
        linarith
      _ = (R.card : ℚ) / (n + 1 / 2) := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hsum : (∑ v ∈ X, f.val v) = (∑ v ∈ R, f.val v) + f.val u + ∑ v ∈ Y, f.val v := by
    rw [← Finset.sum_sdiff hYX, ← Finset.sum_erase_add (X \ Y) f.val hu']
  have hleft : 1 - m / (n - 1 / 2) - (R.card : ℚ) / (n + 1 / 2) <
      1 / ((G.degree u : ℚ) + 1 / 2) := by
    linarith [h.1 u]
  let q : ℚ := 3 / 2 - m / (n - 1 / 2)
  have hratio : m / (n - 1 / 2) < 1 := (div_lt_one hn).mpr (by linarith)
  have hq : 0 < q := by dsimp [q]; linarith
  have hrewrite : 1 - m / (n - 1 / 2) - (R.card : ℚ) / (n + 1 / 2) =
      q / (n + 1 / 2) := by
    apply (eq_div_iff (ne_of_gt hn')).mpr
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hn')]
    dsimp [q]
    linear_combination -hcard - div_mul_cancel₀ m (ne_of_gt hn)
  rw [hrewrite] at hleft
  have hdu : 0 < (G.degree u : ℚ) + 1 / 2 := by positivity
  have hmul := (div_lt_div_iff₀ hn' hdu).mp hleft
  have hdiv : (G.degree u : ℚ) + 1 / 2 < (n + 1 / 2) / q := by
    apply (lt_div_iff₀ hq).mpr
    simpa only [mul_comm, one_mul] using hmul
  change (G.degree u : ℚ) < (n + 1 / 2) / q - 1 / 2
  linarith
