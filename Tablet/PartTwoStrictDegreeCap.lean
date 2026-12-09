import Tablet.MinimumNeighborDegree
import Tablet.DangerousCycleBlowup

open scoped Classical

-- [TABLET NODE: PartTwoStrictDegreeCap]
theorem PartTwoStrictDegreeCap {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) {P : Fin 5 → Finset V}
    (hP : DangerousCycleBlowup G f P) (h2 : 2 ≤ (P 2).card) {w : V} (hw : w ∈ P 2) :
    G.degree w < 2 * G.minDegree := by
-- BODY
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (P 1).card by rw [hP.singleton_one]; decide)
  have vd := hP.min_vertices v (Finset.mem_union_right _ hv)
  have adj {z : V} (hz : z ∈ P 2) : G.Adj v z :=
    hP.consecutive 1 (Finset.mem_union_left _ hv) (Finset.mem_union_right _ hz)
      (fun e ↦ Finset.disjoint_left.mp (hP.disjoint (by decide : (1 : Fin 5) ≠ 2)) (e ▸ hv) hz)
  let K := insert v (G.neighborFinset v)
  let L := K.filter (fun z ↦ G.degree z = G.degree v)
  have hi {z : V} (hz : z ∈ P 2) := hP.higher_vertices z (Finset.mem_union_left _ hz)
  have sub : P 2 ⊆ K \ L := by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr (adj hz)),
      fun e ↦ (hi hz).not_gt (by rw [(Finset.mem_filter.mp e).2, vd]; omega)⟩
  have cnt := Finset.card_sdiff_add_card_eq_card (show L ⊆ K from Finset.filter_subset _ _)
  have sz : K.card = G.minDegree + 1 := by
    dsimp only [K]
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _),
      G.card_neighborFinset_eq_degree, vd]
  have bound := (MinimumNeighborDegree h v w vd (adj hw)).2 (by rw [vd]; exact hi hw)
  let t : ℚ := G.minDegree
  let a := t+1/2
  let q := 3/2 - (L.card : ℚ)/a
  change (G.degree w : ℚ) < ((G.degree v : ℚ)+3/2) /
    (3/2-(L.card : ℚ)/((G.degree v : ℚ)+1/2)) - 1/2 at bound
  rw [vd] at bound
  change (G.degree w : ℚ) < (t+3/2)/q-1/2 at bound
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have ha : 0 < a := by dsimp only [a]; linarith only [ht]
  have lm : (L.card : ℚ)+1 ≤ t := by
    dsimp only [t]
    have := Finset.card_le_card sub
    exact_mod_cast (show L.card+1 ≤ G.minDegree by omega)
  have ident : q*a = (3/2)*a - L.card := by
    dsimp only [q]
    rw [sub_mul, div_mul_cancel₀ _ ha.ne']
  have hq : 0 < q := by
    apply pos_of_mul_pos_left (b := a) _ ha.le
    rw [ident]
    dsimp only [a]
    linarith only [lm,ht]
  have lower : t/2+7/4 ≤ q*a := by
    rw [ident]; dsimp only [a]; linarith only [lm]
  have cut : (t+3/2)/q ≤ 2*t+1/2 := by
    apply (div_le_iff₀ hq).mpr
    apply (mul_le_mul_iff_left₀ ha).mp
    rw [mul_assoc]
    calc
      (t+3/2)*a ≤ (2*t+1/2)*(t/2+7/4) := by dsimp only [a]; nlinarith only [ht]
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (by linarith only [ht])
  have result : (G.degree w : ℚ) < 2*t := by linarith only [bound,cut]
  dsimp only [t] at result
  exact_mod_cast result
