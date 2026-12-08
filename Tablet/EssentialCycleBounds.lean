import Tablet.EssentialCycleRestriction
import Tablet.MinimumNeighborDegree

open scoped Classical

-- [TABLET NODE: EssentialCycleBounds]
theorem EssentialCycleBounds {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) {P : Fin 5 → Finset V}
    (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) :
    let T := P 2 ∪ P 3 ∪ P 4
    let δ := G.minDegree
    δ + 1 ≤ T.card ∧ T.card ≤ 2 * δ + 1 ∧ T.card ≤ 2 * X.card ∧
    (P 0).card + (P 2).card ≤ δ ∧ G.degree u ≤ 2 * δ ∧ G.degree w ≤ 2 * δ ∧
    (∀ x ∈ T, x ∉ X → (G.degree x : ℚ) <
      ((T.card : ℚ) + 1 / 2) / (3 / 2 - (X.card : ℚ) / ((T.card : ℚ) - 1 / 2)) - 1 / 2) ∧
    (u ∈ X → (P 0).card = (P 2).card ∧ ∀ x ∈ P 2, ¬ G.Adj u x) ∧
    (Disjoint X (P 3) → 2 * (P 0).card = δ ∧ 2 * (P 2).card = δ) := by
-- BODY
  intro T δ
  have cardPair (i j : Fin 5) (hij : i ≠ j) :
      (P i ∪ P j).card = (P i).card + (P j).card :=
    Finset.card_union_of_disjoint (hP.disjoint hij)
  have cardTriple (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (P i ∪ P j ∪ P k).card = (P i).card + (P j).card + (P k).card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hP.disjoint hik, hP.disjoint hjk⟩), cardPair i j hij]
  have hTcard : T.card = (P 2).card + (P 3).card + 1 := by
    change (P 2 ∪ P 3 ∪ P 4).card = _
    rw [cardTriple 2 3 4 (by decide) (by decide) (by decide), hP.singleton_four]
  have h123 : (P 1 ∪ P 2 ∪ P 3).card = T.card := by
    rw [cardTriple 1 2 3 (by decide) (by decide) (by decide), hP.singleton_one, hTcard]
    omega
  have hv : v ∈ P 1 := by simp only [he.part_one, Finset.mem_singleton]
  have hu : u ∈ P 4 := by simp only [he.part_four, Finset.mem_singleton]
  have edge (i : Fin 5) {x y : V} (hx : x ∈ P i) (hy : y ∈ P (i + 1)) : G.Adj x y := by
    apply hP.consecutive i (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
    rintro rfl
    have hne : i ≠ i + 1 := by fin_cases i <;> decide
    exact Finset.disjoint_left.mp (hP.disjoint hne) hx hy
  have within (i : Fin 5) {x y : V} (hx : x ∈ P i) (hy : y ∈ P i) (hne : x ≠ y) :
      G.Adj x y :=
    hP.consecutive i (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) hne

  -- Count the neighbors forced by the two cliques incident with each part.
  have sub2 {x : V} (hx : x ∈ P 2) :
      (P 1 ∪ P 2 ∪ P 3).erase x ⊆ G.neighborFinset x := by
    intro y hy
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    apply (G.mem_neighborFinset x y).mpr
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact (edge 1 hy hx).symm
      · exact within 2 hx hy hne.symm
    · exact edge 2 hx hy
  have sub3 {x : V} (hx : x ∈ P 3) : T.erase x ⊆ G.neighborFinset x := by
    intro y hy
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    apply (G.mem_neighborFinset x y).mpr
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact (edge 2 hy hx).symm
      · exact within 3 hx hy hne.symm
    · exact edge 3 hx hy
  have subU : P 0 ∪ P 3 ⊆ G.neighborFinset u := by
    intro y hy
    apply (G.mem_neighborFinset u y).mpr
    rcases Finset.mem_union.mp hy with hy | hy
    · exact edge 4 hu hy
    · exact (edge 3 hy hu).symm
  have subV : P 0 ∪ P 2 ⊆ G.neighborFinset v := by
    intro y hy
    apply (G.mem_neighborFinset v y).mpr
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (edge 0 hy hv).symm
    · exact edge 1 hv hy
  have hvdeg : G.degree v = δ := hP.min_vertices v (Finset.mem_union_right _ hv)
  have h02 := Finset.card_le_card subV
  rw [cardPair 0 2 (by decide), G.card_neighborFinset_eq_degree, hvdeg] at h02
  have h03 := Finset.card_le_card subU
  rw [cardPair 0 3 (by decide), G.card_neighborFinset_eq_degree] at h03
  have hsize := hP.size_two
  obtain ⟨z, hz⟩ : (P 0).Nonempty := Finset.card_pos.mp
    ((Finset.card_pos.mpr ⟨w, he.part_two⟩).trans_le hsize)
  have hzdeg : G.degree z = δ := hP.min_vertices z (Finset.mem_union_left _ hz)
  have hU := (MinimumNeighborDegree h z u hzdeg (edge 4 hu hz).symm).1
  have hW := (MinimumNeighborDegree h v w hvdeg (edge 1 hv he.part_two)).1
  rw [hzdeg] at hU
  rw [hvdeg] at hW
  have near (x : V) (hx : x ∈ T) : T.card - 1 ≤ G.degree x := by
    rcases Finset.mem_union.mp hx with hx23 | hx4
    · rcases Finset.mem_union.mp hx23 with hx2 | hx3
      · have hm : x ∈ P 1 ∪ P 2 ∪ P 3 :=
          Finset.mem_union_left _ (Finset.mem_union_right _ hx2)
        simpa only [Finset.card_erase_of_mem hm, h123, G.card_neighborFinset_eq_degree]
          using Finset.card_le_card (sub2 hx2)
      · simpa only [Finset.card_erase_of_mem hx, G.card_neighborFinset_eq_degree]
          using Finset.card_le_card (sub3 hx3)
    · have heq : x = u := by simpa only [he.part_four, Finset.mem_singleton] using hx4
      rw [heq, hTcard]
      omega
  have hwT : w ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _ he.part_two)
  have upper : T.card ≤ 2 * δ + 1 := by
    have := near w hwT
    omega

  have mass : 1 < T.sum f.val := hP.overweight
  have lower : δ + 1 ≤ T.card := by
    have hd : 0 < (δ : ℚ) + 1 / 2 := by positivity
    have hcap : T.sum f.val ≤ (T.card : ℚ) / ((δ : ℚ) + 1 / 2) := by
      calc
        T.sum f.val ≤ T.sum (fun _ ↦ 1 / ((δ : ℚ) + 1 / 2)) := by
          apply Finset.sum_le_sum
          intro x _
          have hx : (δ : ℚ) ≤ G.degree x := by exact_mod_cast G.minDegree_le_degree x
          exact (h.admissible.1 x).trans (one_div_le_one_div_of_le hd (add_le_add hx le_rfl))
        _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
    have hlt := (lt_div_iff₀ hd).mp (mass.trans_le hcap)
    have hlt' : (δ : ℚ) < T.card := by linarith only [hlt]
    exact (show δ < T.card by exact_mod_cast hlt')
  have low : X = T.filter (fun x ↦ G.degree x = T.card - 1) := he.low
  have memLow (x : V) : x ∈ X ↔ x ∈ T ∧ G.degree x = T.card - 1 := by
    rw [low, Finset.mem_filter]
  have hXT : X ⊆ T := fun x hx ↦ ((memLow x).mp hx).1
  have high (x : V) (hx : x ∈ T) (hx' : x ∉ X) : T.card ≤ G.degree x := by
    have hne : G.degree x ≠ T.card - 1 := fun e ↦ hx' ((memLow x).mpr ⟨hx, e⟩)
    have := near x hx
    omega
  have half : T.card ≤ 2 * X.card := by
    let H := T \ X
    let n : ℚ := T.card
    let a : ℚ := n - 1 / 2
    have hn : (1 : ℚ) ≤ n := by
      dsimp only [n]
      exact_mod_cast (show 1 ≤ T.card by omega)
    have ha : 0 < a := by dsimp [a]; linarith only [hn]
    have hb : 0 < a + 1 := by positivity
    have cap (S : Finset V) (d : ℚ) (hd : 0 < d)
        (hS : ∀ x ∈ S, d ≤ (G.degree x : ℚ) + 1 / 2) : S.sum f.val ≤ S.card / d := by
      calc
        S.sum f.val ≤ S.sum (fun _ ↦ 1 / d) := Finset.sum_le_sum fun x hx ↦
          (h.admissible.1 x).trans (one_div_le_one_div_of_le hd (hS x hx))
        _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
    have hX := cap X a ha (by
      intro x hx
      have hbase := near x (hXT hx)
      have hsucc : n ≤ (G.degree x : ℚ) + 1 := by
        dsimp only [n]
        exact_mod_cast (show T.card ≤ G.degree x + 1 by omega)
      dsimp [a]
      linarith only [hsucc])
    have hH := cap H (a + 1) hb (by
      intro x hx
      obtain ⟨hxT, hxX⟩ := Finset.mem_sdiff.mp hx
      have hxdeg : n ≤ (G.degree x : ℚ) := by
        dsimp only [n]
        exact_mod_cast high x hxT hxX
      dsimp [a]
      linarith only [hxdeg])
    have hsplit : H.sum f.val + X.sum f.val = T.sum f.val := Finset.sum_sdiff hXT
    have hbound : 1 < (H.card : ℚ) / (a + 1) + (X.card : ℚ) / a := by
      linarith only [mass, hsplit, hH, hX]
    rw [div_add_div _ _ hb.ne' ha.ne'] at hbound
    have hmul := (lt_div_iff₀ (mul_pos hb ha)).mp hbound
    have hcount : (H.card : ℚ) + (X.card : ℚ) = n := by
      dsimp only [n, H]
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hXT
    have hshift : n = a + 1 / 2 := by dsimp [a]; ring
    rw [hshift] at hcount
    have hstrict : n - 1 / 2 < 2 * (X.card : ℚ) := by
      nlinarith only [hmul, congrArg (· * a) hcount, hshift]
    by_contra! hsmall
    have hgap : 2 * (X.card : ℚ) + 1 ≤ n := by
      dsimp only [n]
      exact_mod_cast (show 2 * X.card + 1 ≤ T.card from hsmall)
    linarith only [hgap, hstrict]
  refine ⟨lower, upper, half, h02, hU, hW,
    OverweightSetDegreeBound h.admissible T X hXT mass (fun x hx ↦ near x (hXT hx)) high, ?_, ?_⟩
  · intro huX
    have hdeg := ((memLow u).mp huX).2
    have heq : (P 0).card = (P 2).card := by omega
    have hfull : P 0 ∪ P 3 = G.neighborFinset u := by
      apply Finset.eq_of_subset_of_card_le subU
      rw [G.card_neighborFinset_eq_degree, cardPair 0 3 (by decide)]
      omega
    refine ⟨heq, ?_⟩
    intro x hx hadj
    have hm := (G.mem_neighborFinset u x).mpr hadj
    rw [← hfull] at hm
    rcases Finset.mem_union.mp hm with hx0 | hx3
    · exact Finset.disjoint_left.mp (hP.disjoint (show (0 : Fin 5) ≠ 2 by decide)) hx0 hx
    · exact Finset.disjoint_left.mp (hP.disjoint (show (2 : Fin 5) ≠ 3 by decide)) hx hx3
  · intro hdis
    have h24 : X ⊆ P 2 ∪ P 4 := by
      intro x hx
      rcases Finset.mem_union.mp (hXT hx) with hx23 | hx4
      · rcases Finset.mem_union.mp hx23 with hx2 | hx3
        · exact Finset.mem_union_left _ hx2
        · exact (Finset.disjoint_left.mp hdis hx hx3).elim
      · exact Finset.mem_union_right _ hx4
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    have hxhi := hP.higher_vertices x (h24 hx)
    change δ + 1 ≤ G.degree x at hxhi
    have hxlo := ((memLow x).mp hx).2
    have hm := Finset.card_le_card h24
    rw [cardPair 2 4 (by decide), hP.singleton_four] at hm
    constructor <;> omega
