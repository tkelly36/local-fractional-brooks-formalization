import Tablet.OverweightSetDegreeBound
import Tablet.ClosedNeighborhoodDemand

open scoped Classical

-- [TABLET NODE: MinimumNeighborDegree]
theorem MinimumNeighborDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) (v u : V)
    (hv : G.degree v = G.minDegree) (hu : G.Adj v u) :
    G.degree u ≤ 2 * G.degree v ∧
    (G.degree v < G.degree u →
      (G.degree u : ℚ) < ((G.degree v : ℚ) + 3 / 2) /
        (3 / 2 - (((insert v (G.neighborFinset v)).filter
          (fun w ↦ G.degree w = G.degree v)).card : ℚ) / ((G.degree v : ℚ) + 1 / 2)) - 1 / 2) := by
-- BODY
  have hmin (w : V) : G.degree v ≤ G.degree w := hv ▸ G.minDegree_le_degree w
  by_cases heq : G.degree u = G.degree v
  · exact ⟨by omega, fun hlt ↦ (hlt.ne heq.symm).elim⟩
  have hlt : G.degree v < G.degree u := lt_of_le_of_ne (hmin u) (Ne.symm heq)
  let X := insert v (G.neighborFinset v)
  let Y := X.filter (fun w ↦ G.degree w = G.degree v)
  have hYX : Y ⊆ X := Finset.filter_subset _ _
  have huX : u ∈ X := Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hu)
  have huY : u ∉ Y := fun hm ↦ hlt.ne (Finset.mem_filter.mp hm).2.symm
  have hXcard : X.card = G.degree v + 1 := by
    dsimp [X]
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree]
  have hYcard : Y.card ≤ G.degree v := by
    have hsub : Y ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨hYX, fun e ↦ huY (e.symm ▸ huX)⟩
    have hcard := Finset.card_lt_card hsub
    omega
  have hmass : 1 < X.sum f.val := by
    dsimp [X]
    rw [Finset.sum_insert (G.notMem_neighborFinset_self v)]
    exact ClosedNeighborhoodDemand h v
  have hYdeg (w : V) (hw : w ∈ Y) : X.card - 1 ≤ G.degree w := by
    rw [hXcard, (Finset.mem_filter.mp hw).2]
    simp
  have hXdeg (w : V) (hw : w ∈ X) (hwY : w ∉ Y) : X.card ≤ G.degree w := by
    have hne : G.degree w ≠ G.degree v := fun e ↦ hwY (Finset.mem_filter.mpr ⟨hw, e⟩)
    rw [hXcard]
    exact lt_of_le_of_ne (hmin w) hne.symm
  have hbound := OverweightSetDegreeBound h.admissible X Y hYX hmass hYdeg hXdeg u huX huY
  let d : ℚ := G.degree v
  let q : ℚ := 3 / 2 - (Y.card : ℚ) / (d + 1 / 2)
  have hXcardQ : (X.card : ℚ) = d + 1 := by
    dsimp [d]
    exact_mod_cast hXcard
  rw [hXcardQ, show d + 1 + 1 / 2 = d + 3 / 2 by ring,
    show d + 1 - 1 / 2 = d + 1 / 2 by ring] at hbound
  change (G.degree u : ℚ) < (d + 3 / 2) / q - 1 / 2 at hbound
  refine ⟨?_, fun _ ↦ hbound⟩
  have hm : (Y.card : ℚ) ≤ d := by
    dsimp [d]
    exact_mod_cast hYcard
  have hd : 0 < d + 1 / 2 := by dsimp [d]; positivity
  have hden : 0 < 2 * (d + 1 / 2) := by positivity
  have hqLower : (d + 3 / 2) / (2 * (d + 1 / 2)) ≤ q := by
    calc
      (d + 3 / 2) / (2 * (d + 1 / 2)) = 3 / 2 - d / (d + 1 / 2) := by
        symm
        apply (eq_div_iff hden.ne').mpr
        rw [sub_mul, mul_comm 2 (d + 1 / 2), ← mul_assoc (d / (d + 1 / 2)),
          div_mul_cancel₀ _ hd.ne']
        ring
      _ ≤ q := sub_le_sub_left (div_le_div_of_nonneg_right hm hd.le) _
  have hq : 0 < q := (div_pos (by dsimp [d]; positivity) hden).trans_le hqLower
  have hcap : (d + 3 / 2) / q ≤ 2 * (d + 1 / 2) := by
    apply (div_le_iff₀ hq).mpr
    simpa only [mul_comm] using (div_le_iff₀ hden).mp hqLower
  by_contra! htooLarge
  have hsucc : 2 * G.degree v + 1 ≤ G.degree u := htooLarge
  have hsuccQ : 2 * d + 1 ≤ (G.degree u : ℚ) := by
    dsimp [d]
    exact_mod_cast hsucc
  linarith
