import Tablet.Turtle
import Tablet.EssentialCycleBounds

open scoped Classical

-- [TABLET NODE: TurtleNeighborhoods]
theorem TurtleNeighborhoods {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) {P : Fin 5 → Finset V}
    (t : Turtle G f P) {x : V} (hx : x ∈ P 0 ∪ P 1) :
    let A := P 0 ∪ P 1
    let C := P 3
    ∃ v u w b c : V, A = {x, v} ∧ P 2 ∪ P 4 = {u, w} ∧ u ≠ w ∧
      C.card = 2 ∧ (∀ p ∈ C, G.degree p = 3 ∧ G.neighborFinset p = {u, w} ∪ C.erase p) ∧
      G.degree x = 2 ∧ G.degree v = 2 ∧ G.degree u = 4 ∧ G.degree w = 4 ∧
      b ∉ A ∧ c ∉ A ∧ G.degree b = 2 ∧ G.degree c = 2 ∧
      G.neighborFinset x = {v, u} ∧ G.neighborFinset v = {x, w} ∧
      G.neighborFinset u = {x, b} ∪ C ∧ G.neighborFinset w = {v, c} ∪ C := by
-- BODY
  classical
  intro A C
  obtain ⟨v, u, w, X, r, cX, du, dw, outside⟩ := t.restriction
  let T := P 2 ∪ P 3 ∪ P 4
  have d := t.blowup
  have upper : T.card ≤ 2 * X.card := (EssentialCycleBounds h d r).2.2.1
  have sum02 := (EssentialCycleBounds h d r).2.2.2.1
  rw [t.min_degree] at sum02
  have pos2 := Finset.card_pos.mpr (show (P 2).Nonempty from ⟨w, r.part_two⟩)
  have le20 := d.size_two
  have c2 : (P 2).card = 1 := by omega
  obtain ⟨a, p0⟩ := Finset.card_eq_one.mp (show (P 0).card = 1 by omega)
  have p2 : P 2 = {w} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr r.part_two)
      (by simp [c2])).symm
  have count : T.card = C.card + 2 := by
    change (P 2 ∪ P 3 ∪ P 4).card = (P 3).card + 2
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨d.disjoint (by decide), d.disjoint (by decide)⟩),
      Finset.card_union_of_disjoint (d.disjoint (by decide)), c2, d.singleton_four]
    omega
  have low (p : V) : p ∈ X ↔ p ∈ T ∧ G.degree p = T.card - 1 := by
    rw [r.low, Finset.mem_filter]
  have sub : X ⊆ C := by
    intro p hp
    obtain ⟨hpT, dp⟩ := (low p).mp hp
    simp only [T, p2, r.part_four, Finset.mem_union, Finset.mem_singleton] at hpT
    rcases hpT with (rfl | h3) | rfl
    · omega
    · exact h3
    · omega
  have size := Finset.card_le_card sub
  have cC : C.card = 2 := by omega
  have CX : X = C := Finset.eq_of_subset_of_card_le sub (by omega)
  have dc (p : V) (hp : p ∈ C) : G.degree p = 3 := by
    have := ((low p).mp (CX.symm ▸ hp)).2
    omega
  have ha : a ∈ P 0 := p0 ▸ Finset.mem_singleton_self _
  have hv : v ∈ P 1 := r.part_one ▸ Finset.mem_singleton_self _
  have hu : u ∈ P 4 := r.part_four ▸ Finset.mem_singleton_self _
  have hw := r.part_two
  have apart (i j : Fin 5) (ne : i ≠ j) {y z : V} (hy : y ∈ P i) (hz : z ∈ P j) :
      y ≠ z := fun eq ↦ Finset.disjoint_left.mp (d.disjoint ne) hy (eq ▸ hz)
  have link (i : Fin 5) {y z : V} (hy : y ∈ P i) (hz : z ∈ P (i+1)) : G.Adj y z :=
    d.consecutive i (Finset.mem_union_left _ hy) (Finset.mem_union_right _ hz)
      (apart _ _ (by fin_cases i <;> decide) hy hz)
  have au := (link 4 hu ha).symm
  have av := link 0 ha hv
  have vw := link 1 hv hw
  have uw := apart 4 2 (by decide) hu hw
  have da := (d.min_vertices a (Finset.mem_union_left _ ha)).trans t.min_degree
  have dv := (d.min_vertices v (Finset.mem_union_right _ hv)).trans t.min_degree
  have pairA : A = {a, v} := by simp [A, p0, r.part_one]
  have pairE : P 2 ∪ P 4 = {u, w} := by simp [p2, r.part_four, Finset.pair_comm]
  obtain ⟨b, ob, ub, db⟩ := outside u (by simp)
  obtain ⟨c, oc, wc, dz⟩ := outside w (by simp)
  have full (y : V) (N : Finset V) (incl : ∀ z ∈ N, G.Adj y z)
      (card : G.degree y = N.card) : G.neighborFinset y = N := by
    symm
    apply Finset.eq_of_subset_of_card_le (fun z hz ↦ (G.mem_neighborFinset y z).mpr (incl z hz))
    rw [G.card_neighborFinset_eq_degree, card]
  have two (y l e : V) (dy : G.degree y = 2) (ne : l ≠ e) (yl : G.Adj y l) (ye : G.Adj y e) :
      G.neighborFinset y = {l, e} := by
    apply full
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · exact dy.trans (Finset.card_pair_eq_two_iff.mpr ne).symm
  have Na := two a v u da (apart 1 4 (by decide) hv hu) av au
  have Nv := two v a w dv (apart 0 2 (by decide) ha hw) av.symm vw
  have Nc (p : V) (hp : p ∈ C) : G.neighborFinset p = {u, w} ∪ C.erase p := by
    apply full
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase] at hz
      rcases hz with (rfl | rfl) | ⟨ne, hz⟩
      · exact link 3 hp hu
      · exact (link 2 hw hp).symm
      · exact d.consecutive 3 (Finset.mem_union_left _ hp) (Finset.mem_union_left _ hz) ne.symm
    · have dis : Disjoint ({u,w} : Finset V) (C.erase p) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        have deg := dc z (Finset.mem_of_mem_erase hz')
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> omega
      rw [Finset.card_union_of_disjoint dis, Finset.card_pair_eq_two_iff.mpr uw,
        Finset.card_erase_of_mem hp, cC, dc p hp]
  have endN (e l z : V) (de : G.degree e = 4) (dl : G.degree l = 2) (dz' : G.degree z = 2)
      (ne : l ≠ z) (el : G.Adj e l) (ez : G.Adj e z) (core : ∀ p ∈ C, G.Adj e p) :
      G.neighborFinset e = {l, z} ∪ C := by
    apply full
    · intro p hp
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with (rfl | rfl) | hp
      · exact el
      · exact ez
      · exact core p hp
    · have dis : Disjoint ({l,z} : Finset V) C := by
        apply Finset.disjoint_left.mpr
        intro p hp hC
        have := dc p hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> omega
      rw [Finset.card_union_of_disjoint dis, Finset.card_pair_eq_two_iff.mpr ne, cC, de]
  have Nu := endN u a b du da db (fun eq ↦ ob (eq ▸ Finset.mem_union_left _ ha))
    au.symm ub (fun p hp ↦ (link 3 hp hu).symm)
  have Nw := endN w v c dw dv dz (fun eq ↦ oc (eq ▸ Finset.mem_union_right _ hv))
    vw.symm wc (fun p hp ↦ link 2 hw hp)
  change x ∈ A at hx
  rw [pairA, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨v, u, w, b, c, pairA, pairE, uw, cC, fun p hp ↦ ⟨dc p hp, Nc p hp⟩,
      da, dv, du, dw, ob, oc, db, dz, Na, Nv, Nu, Nw⟩
  · rw [Finset.pair_comm] at pairA pairE
    refine ⟨a, w, u, c, b, pairA, pairE, uw.symm, cC, fun p hp ↦ ⟨dc p hp, ?_⟩,
      dv, da, dw, du, oc, ob, dz, db, Nv, Na, Nw, Nu⟩
    rw [Finset.pair_comm w u, Nc p hp]
