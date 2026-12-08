import Tablet.ClosedNeighborhoodDemand

open scoped Classical

-- [TABLET NODE: MinimumNeighborCount]
theorem MinimumNeighborCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) (v : V) (hv : G.degree v = G.minDegree) :
    (((G.neighborFinset v).filter (fun u ↦ G.degree v < G.degree u)).card : ℚ) <
      ((G.degree v : ℚ) + 3 / 2) / 2 := by
-- BODY
  let N := G.neighborFinset v
  let p (u : V) := G.degree v < G.degree u
  let H := N.filter p
  let L := N.filter (fun u ↦ ¬ p u)
  let d : ℚ := G.degree v
  let r : ℚ := H.card
  let a : ℚ := d + 1 / 2
  have ha : 0 < a := by dsimp [a, d]; positivity
  have ha' : 0 < a + 1 := by positivity
  have hcardNat : H.card + L.card = G.degree v :=
    (Finset.card_filter_add_card_filter_not (s := N) p).trans (G.card_neighborFinset_eq_degree v)
  have hcard : r + (L.card : ℚ) = d := by
    dsimp [r, d]
    exact_mod_cast hcardNat
  have hH : H.sum f.val ≤ r / (a + 1) := by
    calc
      H.sum f.val ≤ H.sum (fun _ ↦ 1 / (a + 1)) := by
        refine Finset.sum_le_sum fun u hu ↦ (h.admissible.1 u).trans ?_
        have hdeg : G.degree v + 1 ≤ G.degree u := (Finset.mem_filter.mp hu).2
        have hdegQ : d + 1 ≤ (G.degree u : ℚ) := by
          dsimp [d]
          exact_mod_cast hdeg
        apply one_div_le_one_div_of_le ha'
        dsimp [a]
        linarith only [hdegQ]
      _ = r / (a + 1) := by simp [r, nsmul_eq_mul, div_eq_mul_inv]
  have hL : L.sum f.val ≤ (L.card : ℚ) / a := by
    calc
      L.sum f.val ≤ L.sum (fun _ ↦ 1 / a) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have hle : G.degree u ≤ G.degree v := le_of_not_gt (Finset.mem_filter.mp hu).2
        have hmin : G.degree v ≤ G.degree u := hv ▸ G.minDegree_le_degree u
        have heq := le_antisymm hle hmin
        simpa only [a, d, heq] using h.admissible.1 u
      _ = (L.card : ℚ) / a := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hsplit : H.sum f.val + L.sum f.val = N.sum f.val :=
    Finset.sum_filter_add_sum_filter_not N p f.val
  have hlower : 1 < f.val v + N.sum f.val := ClosedNeighborhoodDemand h v
  rw [← hsplit] at hlower
  have hvbound : f.val v ≤ 1 / a := h.admissible.1 v
  -- The vertex v contributes one extra term to the degree-d class.
  have hupper : 1 < (d + 1 - r) / a + r / (a + 1) := by
    have hcount : d + 1 - r = (L.card : ℚ) + 1 := by linarith only [hcard]
    rw [hcount, add_div]
    linarith only [hlower, hvbound, hH, hL]
  have hcombine : (d + 1 - r) / a + r / (a + 1) =
      ((d + 1) * (a + 1) - r) / (a * (a + 1)) := by
    field_simp [ha.ne', ha'.ne']
    ring
  rw [hcombine] at hupper
  have hmul := (lt_div_iff₀ (mul_pos ha ha')).mp hupper
  rw [one_mul] at hmul
  have hshift : d + 1 = a + 1 / 2 := by dsimp [a]; ring
  rw [hshift] at hmul
  have hr : r < (a + 1) / 2 := by nlinarith only [hmul]
  change r < (d + 3 / 2) / 2
  linarith only [hr, show a = d + 1 / 2 from rfl]
