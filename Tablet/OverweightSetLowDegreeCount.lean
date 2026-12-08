import Tablet.AdmissibleBrooksDemand

open scoped Classical

-- [TABLET NODE: OverweightSetLowDegreeCount]
theorem OverweightSetLowDegreeCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : AdmissibleBrooksDemand G f) (T : Finset V)
    (hmass : 1 < T.sum f.val) (hdeg : ∀ x ∈ T, T.card - 1 ≤ G.degree x) :
    T.card ≤ 2 * (T.filter (fun x ↦ G.degree x = T.card - 1)).card := by
-- BODY
  let L := T.filter (fun x ↦ G.degree x = T.card - 1)
  let H := T \ L
  let n : ℚ := T.card
  let a : ℚ := n - 1 / 2
  have hT : T.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hmass
    norm_num at hmass
  have hn : (1 : ℚ) ≤ n := by
    dsimp [n]
    exact_mod_cast (show 1 ≤ T.card from hT.card_pos)
  have ha : 0 < a := by dsimp [a]; linarith only [hn]
  have hb : 0 < a + 1 := by positivity
  have hsub : L ⊆ T := Finset.filter_subset _ _
  have hcount : (H.card : ℚ) + (L.card : ℚ) = n := by
    dsimp [n]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hL : L.sum f.val ≤ (L.card : ℚ) / a := by
    calc
      L.sum f.val ≤ L.sum (fun _ ↦ 1 / a) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxdeg := (Finset.mem_filter.mp hx).2
        have hsucc : T.card ≤ G.degree x + 1 := by omega
        have hsuccQ : n ≤ (G.degree x : ℚ) + 1 := by
          dsimp [n]
          exact_mod_cast hsucc
        exact (h.1 x).trans (one_div_le_one_div_of_le ha (by dsimp [a]; linarith only [hsuccQ]))
      _ = (L.card : ℚ) / a := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hH : H.sum f.val ≤ (H.card : ℚ) / (a + 1) := by
    calc
      H.sum f.val ≤ H.sum (fun _ ↦ 1 / (a + 1)) := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hxT, hxL⟩ := Finset.mem_sdiff.mp hx
        have hne : G.degree x ≠ T.card - 1 := fun e ↦ hxL (Finset.mem_filter.mpr ⟨hxT, e⟩)
        have hbase := hdeg x hxT
        have hxdeg : T.card ≤ G.degree x := by omega
        have hxdegQ : n ≤ (G.degree x : ℚ) := by
          dsimp [n]
          exact_mod_cast hxdeg
        exact (h.1 x).trans (one_div_le_one_div_of_le hb (by dsimp [a]; linarith only [hxdegQ]))
      _ = (H.card : ℚ) / (a + 1) := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hsplit : H.sum f.val + L.sum f.val = T.sum f.val := Finset.sum_sdiff hsub
  have hbound : 1 < (H.card : ℚ) / (a + 1) + (L.card : ℚ) / a := by
    linarith only [hmass, hsplit, hH, hL]
  rw [div_add_div _ _ hb.ne' ha.ne'] at hbound
  have hmul := (lt_div_iff₀ (mul_pos hb ha)).mp hbound
  have hshift : n = a + 1 / 2 := by dsimp [a]; ring
  rw [hshift] at hcount
  have hstrict : n - 1 / 2 < 2 * (L.card : ℚ) := by
    nlinarith only [hmul, congrArg (· * a) hcount, hshift]
  change T.card ≤ 2 * L.card
  by_contra! hsmall
  have hgap : 2 * L.card + 1 ≤ T.card := hsmall
  have hgapQ : 2 * (L.card : ℚ) + 1 ≤ n := by
    dsimp [n]
    exact_mod_cast hgap
  linarith only [hgapQ, hstrict]
