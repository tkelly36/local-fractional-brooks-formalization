import Tablet.SkewTurtle
import Tablet.EssentialCycleBounds
import Tablet.CycleBlowupInternalNeighbors

open scoped Classical

-- [TABLET NODE: SkewTurtleBoundary]
theorem SkewTurtleBoundary {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) {P : Fin 5 → Finset V}
    (hs : SkewTurtle G f P) (c0 : (P 0).card = 1) (c2 : (P 2).card = 1) :
    let B := P 0 ∪ P 1 ∪ (P 2 ∪ P 3 ∪ P 4)
    (P 3).card = 2 ∧ ∀ x ∈ B, (∃ y ∉ B, G.Adj x y) ↔ x ∈ P 3 := by
-- BODY
  classical
  intro B
  let T := P 2 ∪ P 3 ∪ P 4
  have d := hs.blowup
  obtain ⟨v, u, w, X, he, cX, du, dw⟩ := hs.restriction
  have p2 : P 2 = {w} :=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he.part_two)
      (by simp [c2]) |>.symm
  have c1 := d.singleton_one
  have c4 := d.singleton_four
  have pair (i j : Fin 5) (ne : i ≠ j) :
      (P i ∪ P j).card = (P i).card + (P j).card :=
    Finset.card_union_of_disjoint (d.disjoint ne)
  have count : T.card = (P 3).card + 2 := by
    unfold T
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨d.disjoint (by decide), d.disjoint (by decide)⟩), pair 2 3 (by decide), c2, c4]
    omega
  have upper : T.card ≤ 2 * X.card := (EssentialCycleBounds h d he).2.2.1
  have low (x : V) : x ∈ X ↔ x ∈ T ∧ G.degree x = T.card - 1 := by
    rw [he.low, Finset.mem_filter]
  have size : T.card = 4 := by
    by_contra hn
    have small : T.card ≤ 3 := by omega
    have sub : X ⊆ P 3 := by
      intro x hx
      obtain ⟨hxT, dx⟩ := (low x).mp hx
      simp only [T, p2, he.part_four, Finset.mem_union, Finset.mem_singleton] at hxT
      rcases hxT with (rfl | hx3) | rfl
      · omega
      · exact hx3
      · omega
    have := Finset.card_le_card sub
    omega
  have c3 : (P 3).card = 2 := by omega
  have endX : P 2 ∪ P 4 = X := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      apply (low x).mpr
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx), ?_⟩
        have e : x = w := by simpa [p2] using hx
        rw [e, dw, size]
      · refine ⟨Finset.mem_union_right _ hx, ?_⟩
        have e : x = u := by simpa [he.part_four] using hx
        rw [e, du, size]
    · rw [pair 2 4 (by decide), c2, c4, cX]
  have apart (i j : Fin 5) (ne : i ≠ j) {x : V} (hx : x ∈ P i) : x ∉ P j :=
    Finset.disjoint_left.mp (d.disjoint ne) hx
  have link (i j : Fin 5) (e : i + 1 = j) (ne : i ≠ j) {x y : V}
      (hx : x ∈ P i) (hy : y ∈ P j) : G.Adj x y := by
    subst j
    exact d.consecutive i (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
      (fun heq ↦ apart _ _ ne hx (heq ▸ hy))
  have full (i j : Fin 5) (ne : i ≠ j) {x : V} (hi : ∀ y ∈ P i, G.Adj x y)
      (hj : ∀ y ∈ P j, G.Adj x y) (dx : G.degree x = (P i).card + (P j).card) :
      G.neighborFinset x = P i ∪ P j := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact (G.mem_neighborFinset _ _).mpr ((Finset.mem_union.mp hy).elim (hi y) (hj y))
    · rw [pair i j ne, G.card_neighborFinset_eq_degree, dx]
  have N0 {x : V} (hx : x ∈ P 0) : G.neighborFinset x = P 4 ∪ P 1 :=
    full 4 1 (by decide) (fun _ hy ↦ (link 4 0 rfl (by decide) hy hx).symm)
      (fun _ hy ↦ link 0 1 rfl (by decide) hx hy)
      (by rw [d.min_vertices x (Finset.mem_union_left _ hx), hs.min_degree, c4, c1])
  have N1 {x : V} (hx : x ∈ P 1) : G.neighborFinset x = P 0 ∪ P 2 :=
    full 0 2 (by decide) (fun _ hy ↦ (link 0 1 rfl (by decide) hy hx).symm)
      (fun _ hy ↦ link 1 2 rfl (by decide) hx hy)
      (by rw [d.min_vertices x (Finset.mem_union_right _ hx), hs.min_degree, c0, c2])
  have N2 {x : V} (hx : x ∈ P 2) : G.neighborFinset x = P 1 ∪ P 3 :=
    full 1 3 (by decide) (fun _ hy ↦ (link 1 2 rfl (by decide) hy hx).symm)
      (fun _ hy ↦ link 2 3 rfl (by decide) hx hy) (by
        have e : x = w := by simpa [p2] using hx
        rw [e, dw, c1, c3])
  have N4 {x : V} (hx : x ∈ P 4) : G.neighborFinset x = P 3 ∪ P 0 :=
    full 3 0 (by decide) (fun _ hy ↦ (link 3 4 rfl (by decide) hy hx).symm)
      (fun _ hy ↦ link 4 0 rfl (by decide) hx hy) (by
        have e : x = u := by simpa [he.part_four] using hx
        rw [e, du, c3, c0])
  refine ⟨c3, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, adj⟩
    have mem := (G.mem_neighborFinset _ _).mpr adj
    simp only [B, Finset.mem_union] at hx hy
    rcases hx with (hx | hx) | ((hx | hx) | hx)
    · rw [N0 hx, Finset.mem_union] at mem
      tauto
    · rw [N1 hx, Finset.mem_union] at mem
      tauto
    · rw [N2 hx, Finset.mem_union] at mem
      tauto
    · exact hx
    · rw [N4 hx, Finset.mem_union] at mem
      tauto
  · intro hx3
    have hxT : x ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ hx3)
    have notX : x ∉ X := by
      rw [← endX, Finset.mem_union]
      exact not_or_intro (apart 3 2 (by decide) hx3) (apart 3 4 (by decide) hx3)
    have lower := (CycleBlowupInternalNeighbors d x hxT).trans
      (Finset.card_le_card Finset.inter_subset_left)
    change T.card - 1 ≤ (G.neighborFinset x).card at lower
    have strict : T.card - 1 < (G.neighborFinset x).card := by
      apply lt_of_le_of_ne lower
      intro eq
      exact notX ((low x).mpr ⟨hxT, (G.card_neighborFinset_eq_degree x) ▸ eq.symm⟩)
    by_contra no
    have sub : G.neighborFinset x ⊆ T.erase x := by
      intro y hy
      have adj := (G.mem_neighborFinset _ _).mp hy
      have hyB : y ∈ B := by
        by_contra out
        exact no ⟨y, out, adj⟩
      refine Finset.mem_erase.mpr ⟨adj.ne.symm, ?_⟩
      rcases Finset.mem_union.mp hyB with hy01 | hyT
      · have rev := (G.mem_neighborFinset _ _).mpr adj.symm
        rcases Finset.mem_union.mp hy01 with hy0 | hy1
        · rw [N0 hy0, Finset.mem_union] at rev
          exact (rev.elim (apart 3 4 (by decide) hx3) (apart 3 1 (by decide) hx3)).elim
        · rw [N1 hy1, Finset.mem_union] at rev
          exact (rev.elim (apart 3 0 (by decide) hx3) (apart 3 2 (by decide) hx3)).elim
      · exact hyT
    have bound := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hxT] at bound
    exact strict.not_ge bound
