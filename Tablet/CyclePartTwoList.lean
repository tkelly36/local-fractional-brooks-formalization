import Tablet.EssentialCycleBounds
import Tablet.AvailablePaletteMeasure
import Tablet.NoSimplicialVertex

open MeasureTheory
open scoped Classical

-- [TABLET NODE: CyclePartTwoList]
theorem CyclePartTwoList {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) (h3 : (X ∩ P 3).Nonempty)
    {x : V} (hx : x ∈ P 2 ∩ X)
    {S : Set V} (hS : Disjoint S (↑(insert x (X ∩ P 3)) : Set V))
    (φ : FractionalColoring (G.induce S))
    (hφ : ∀ y, volume.real (φ.colors y) = (f.val y.val : ℝ)) :
    (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x) := by
-- BODY
  classical
  let W := P 2 ∪ P 3
  let T := W ∪ P 4
  let L := X ∩ P 2
  let R := X ∩ P 3
  let H := W \ X
  let J := X ∩ W
  obtain ⟨hx2, hxX⟩ := Finset.mem_inter.mp hx
  have hxW : x ∈ W := Finset.mem_union_left _ hx2
  have apart {i j : Fin 5} (ij : i ≠ j) {y : V} (hy : y ∈ P i) : y ∉ P j :=
    Finset.disjoint_left.mp (hP.disjoint ij) hy
  have hv : v ∈ P 1 := by simp [he.part_one]
  have hu : u ∈ P 4 := by simp [he.part_four]
  have outside {i : Fin 5} (hi2 : i ≠ 2) (hi3 : i ≠ 3) {y : V} (hy : y ∈ P i) :
      y ∉ W := fun mem ↦ (Finset.mem_union.mp mem).elim (apart hi2 hy) (apart hi3 hy)
  have hvW := outside (by decide) (by decide) hv
  have huW := outside (by decide) (by decide) hu
  have hT : T = insert u W := by simp [T, he.part_four]
  have cardT : T.card = W.card + 1 := by rw [hT, Finset.card_insert_of_notMem huW]
  have low (y : V) : y ∈ X ↔ y ∈ T ∧ G.degree y = T.card - 1 := by
    conv_lhs => rw [he.low]
    exact Finset.mem_filter
  have sub2 {y : V} (hy : y ∈ P 2) :
      insert v (W.erase y) ⊆ G.neighborFinset y := by
    intro z hz
    apply (G.mem_neighborFinset _ _).mpr
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hP.consecutive 1 (Finset.mem_union_right _ hy) (Finset.mem_union_left _ hv)
        (fun e ↦ hvW (e ▸ Finset.mem_union_left _ hy))
    · obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
      exact hP.consecutive 2 (Finset.mem_union_left _ hy) hz hne.symm
  have count2 {y : V} (hy : y ∈ P 2) : (insert v (W.erase y)).card = W.card := by
    rw [Finset.card_insert_of_notMem (fun mem ↦ hvW (Finset.mem_of_mem_erase mem))]
    exact Finset.card_erase_add_one (Finset.mem_union_left _ hy)
  have full : insert v (W.erase x) = G.neighborFinset x := by
    apply Finset.eq_of_subset_of_card_le (sub2 hx2)
    rw [G.card_neighborFinset_eq_degree, (low x |>.mp hxX).2, cardT, count2 hx2]
    omega
  have near {y : V} (hy : y ∈ W) : W.card ≤ G.degree y := by
    rcases Finset.mem_union.mp hy with hy2 | hy3
    · simpa only [count2 hy2, G.card_neighborFinset_eq_degree] using
        Finset.card_le_card (sub2 hy2)
    · have sub : T.erase y ⊆ G.neighborFinset y := by
        intro z hz
        obtain ⟨hne, hzT⟩ := Finset.mem_erase.mp hz
        apply (G.mem_neighborFinset _ _).mpr
        rcases Finset.mem_union.mp hzT with hzW | hz4
        · exact hP.consecutive 2 (Finset.mem_union_right _ hy3) hzW hne.symm
        · exact hP.consecutive 3 (Finset.mem_union_left _ hy3)
            (Finset.mem_union_right _ hz4) hne.symm
      have hyT : y ∈ T := Finset.mem_union_left _ hy
      simpa only [Finset.card_erase_of_mem hyT,
        cardT, Nat.add_sub_cancel, G.card_neighborFinset_eq_degree] using Finset.card_le_card sub
  have high {y : V} (hy : y ∈ H) : T.card ≤ G.degree y := by
    obtain ⟨hyW, hyX⟩ := Finset.mem_sdiff.mp hy
    have ne : G.degree y ≠ T.card - 1 := fun e ↦
      hyX ((low y).mpr ⟨Finset.mem_union_left _ hyW, e⟩)
    have := near hyW
    omega
  have disHL : Disjoint H L := Finset.disjoint_left.mpr fun y hy hL ↦
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hL).1
  have subW : H ∪ L ⊆ W := Finset.union_subset Finset.sdiff_subset
    (Finset.inter_subset_right.trans Finset.subset_union_left)
  have cap (A : Finset V) (d : ℚ) (hle : ∀ y ∈ A, f.val y ≤ 1 / d) :
      A.sum f.val ≤ A.card / d := by
    calc
      _ ≤ A.sum (fun _ ↦ 1 / d) := Finset.sum_le_sum hle
      _ = _ := by simp [div_eq_mul_inv]
  have hH := cap H ((T.card : ℚ) + 1 / 2) (by
    intro y hy
    rw [ht]
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add (by exact_mod_cast high hy) le_rfl))
  have hL := cap L ((T.card : ℚ) - 1 / 2) (by
    intro y hy
    have de := (low y |>.mp (Finset.mem_inter.mp hy).1).2
    rw [cardT, Nat.add_sub_cancel] at de
    rw [ht, de, cardT, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring_nf))
  let N := Finset.univ.filter (fun y : S ↦ G.Adj x y.val)
  let e := Function.Embedding.subtype (· ∈ S)
  let M := N.map e
  have avoids {y : V} (hy : y ∈ S) : y ∉ insert x R := Set.disjoint_left.mp hS hy
  have xin : x ∉ M := by
    intro hxM
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hxM
    exact avoids z.property (Finset.mem_insert.mpr (.inl hz))
  -- Include x's own request before enlarging the colored neighborhood.
  have sub : insert x M ⊆ insert v (H ∪ L) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxX, hx2⟩))
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    have nb := (G.mem_neighborFinset x z.val).mpr (Finset.mem_filter.mp hz).2
    rw [← full] at nb
    rcases Finset.mem_insert.mp nb with hvz | hz'
    · exact Finset.mem_insert.mpr (.inl hvz)
    apply Finset.mem_insert_of_mem
    have hzW := Finset.mem_of_mem_erase hz'
    by_cases hzX : z.val ∈ X
    · apply Finset.mem_union_right
      apply Finset.mem_inter.mpr
      exact ⟨hzX, (Finset.mem_union.mp hzW).resolve_right fun hz3 ↦
        avoids z.property (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hzX, hz3⟩))⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzW, hzX⟩)
  have mass := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun y _ _ ↦ (f.property y).1)
  rw [Finset.sum_insert xin, Finset.sum_insert (fun mem ↦ hvW (subW mem)),
    Finset.sum_union disHL, ht v, hP.min_vertices v (Finset.mem_union_right _ hv)] at mass
  suffices budget : (H.card : ℚ) / (T.card + 1 / 2 : ℚ) +
      (L.card : ℚ) / (T.card - 1 / 2 : ℚ) + 1 / (G.minDegree + 1 / 2 : ℚ) ≤ 1 by
    have rat : f.val x + M.sum f.val ≤ 1 := by linarith only [mass, hH, hL, budget]
    change f.val x + (N.map e).sum f.val ≤ 1 at rat
    rw [Finset.sum_map] at rat
    have real : (f.val x : ℝ) + N.sum (fun z ↦ (f.val z.val : ℝ)) ≤ 1 := by
      exact_mod_cast rat
    have list := (AvailablePaletteMeasure φ x).2
    simp_rw [hφ] at list
    exact (le_sub_iff_add_le.mpr real).trans list
  have jcard : J.card = L.card + R.card := by
    change (X ∩ (P 2 ∪ P 3)).card = _
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    exact (hP.disjoint (by decide : (2 : Fin 5) ≠ 3)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have wh : H.card + J.card = W.card := by
    simpa only [H, J, Finset.inter_comm X W] using Finset.card_sdiff_add_card_inter W X
  have total : H.card + L.card + R.card + 1 = T.card := by omega
  have mx : L.card + R.card + (if u ∈ X then 1 else 0) = X.card := by
    have eq : X ∩ T = X := Finset.inter_eq_left.mpr (fun y hy ↦ ((low y).mp hy).1)
    rw [← jcard]
    conv_rhs => rw [← eq, hT]
    by_cases hm : u ∈ X
    · have split : X ∩ insert u W = insert u J := by
        ext y
        by_cases ey : y = u <;> simp [ey, hm, J]
      simp [hm, split, J, huW]
    · have split : X ∩ insert u W = J := by
        ext y
        by_cases ey : y = u <;> simp [ey, hm, J]
      simp [hm, split]
  obtain ⟨lower, upper, half, size, _⟩ := EssentialCycleBounds h hP he
  change G.minDegree + 1 ≤ T.card at lower
  change T.card ≤ 2 * G.minDegree + 1 at upper
  change T.card ≤ 2 * X.card at half
  have lsize : L.card ≤ (P 2).card := Finset.card_le_card Finset.inter_subset_right
  have lbound : 2 * L.card ≤ G.minDegree := by have := hP.size_two; omega
  have d2 := (NoSimplicialVertex h).2.1
  have rpos : 0 < R.card := Finset.card_pos.mpr h3
  generalize hk : H.card = k at total ⊢
  generalize hl : L.card = l at total mx lbound ⊢
  generalize hr : R.card = r at total mx rpos
  generalize hn : T.card = n at total lower upper half ⊢
  generalize hm : X.card = m at mx half
  generalize hd : G.minDegree = d at lower upper lbound d2 ⊢
  clear * - total mx lower upper half lbound d2 rpos
  let a : ℚ := (d : ℚ) + 1 / 2
  let b : ℚ := (n : ℚ) + 1 / 2
  let c : ℚ := (n : ℚ) - 1 / 2
  have D : (2 : ℚ) ≤ d := by exact_mod_cast d2
  have Nlo : (d : ℚ) + 1 ≤ n := by exact_mod_cast lower
  have Nhi : (n : ℚ) ≤ 2 * d + 1 := by exact_mod_cast upper
  have Lhi : 2 * (l : ℚ) ≤ d := by exact_mod_cast lbound
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; linarith only [D, Nlo]
  have bc : b = c + 1 := by dsimp [b, c]; ring
  -- Scaling by b charges each low-degree vertex one extra 1/c.
  suffices scaled : (k : ℚ) + l + l / c + b / a ≤ b by
    change (k : ℚ) / b + l / c + 1 / a ≤ 1
    have expand : (l : ℚ) / c * b = l + l / c := by
      rw [bc, mul_add, div_mul_cancel₀ _ hc.ne', mul_one]
    calc
      _ = ((k : ℚ) + l + l / c + b / a) / b := by
        apply (eq_div_iff hb.ne').mpr
        rw [add_mul, add_mul, div_mul_cancel₀ _ hb.ne', expand]
        ring
      _ ≤ b / b := div_le_div_of_nonneg_right scaled hb.le
      _ = 1 := div_self hb.ne'
  have oneExtra : (l : ℚ) / c ≤ 1 := by
    apply (div_le_iff₀ hc).mpr
    dsimp only [c]
    linarith only [Lhi, Nlo, D]
  by_cases many : 2 ≤ r
  · have count : (k : ℚ) + l + 3 ≤ n := by
      exact_mod_cast (show k + l + 3 ≤ n by omega)
    have ratio : b / a ≤ 5 / 2 := by
      apply (div_le_iff₀ ha).mpr
      dsimp only [a, b]
      linarith only [Nhi, D]
    dsimp only [b] at ratio ⊢
    linarith only [count, oneExtra, ratio]
  have rone : r = 1 := by omega
  have count : (k : ℚ) + l + 2 = n := by
    exact_mod_cast (show k + l + 2 = n by omega)
  by_cases huX : u ∈ X
  · suffices extra : (l : ℚ) / c + b / a ≤ 5 / 2 by
      dsimp only [b] at extra ⊢
      linarith only [count, extra]
    by_cases small : n ≤ 2 * d
    · have small' : (n : ℚ) ≤ 2 * d := by exact_mod_cast small
      have lowCost : (l : ℚ) / c ≤ 1 / 2 := by
        apply (div_le_iff₀ hc).mpr
        dsimp only [c]
        linarith only [Lhi, Nlo]
      have ratio : b / a ≤ 2 := by
        apply (div_le_iff₀ ha).mpr
        dsimp only [a, b]
        linarith only [small']
      linarith only [lowCost, ratio]
    · have big : (n : ℚ) = 2 * d + 1 := by
        exact_mod_cast (show n = 2 * d + 1 by omega)
      have lowCost : (l : ℚ) / c ≤ 1 / 4 := by
        apply (div_le_iff₀ hc).mpr
        dsimp only [c]
        linarith only [Lhi, big]
      have ratio : b / a ≤ 11 / 5 := by
        apply (div_le_iff₀ ha).mpr
        dsimp only [a, b]
        linarith only [big, D]
      linarith only [lowCost, ratio]
  · rw [if_neg huX] at mx
    have close : n ≤ d + 2 := by omega
    by_cases regular : n = d + 1 ∨ 4 ≤ d
    · have ratio : b / a ≤ 3 / 2 := by
        apply (div_le_iff₀ ha).mpr
        dsimp only [a, b]
        rcases regular with eq | large
        · have eq' : (n : ℚ) = d + 1 := by exact_mod_cast eq
          linarith only [eq', D]
        · have large' : (4 : ℚ) ≤ d := by exact_mod_cast large
          have close' : (n : ℚ) ≤ d + 2 := by exact_mod_cast close
          linarith only [large', close']
      dsimp only [b] at ratio ⊢
      linarith only [ratio, oneExtra, count]
    · have ex : d = 2 ∧ n = 4 ∧ m = 2 ∧ k = 1 ∧ l = 1 := by omega
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ex
      norm_num [a, b, c]
