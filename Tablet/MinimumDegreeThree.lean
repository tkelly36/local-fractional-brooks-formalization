import Tablet.DegreeTwoInTurtle
import Tablet.TurtleNeighborhoods

open scoped Classical

-- [TABLET NODE: MinimumDegreeThree]
theorem MinimumDegreeThree {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2)) :
    3 ≤ G.minDegree := by
-- BODY
  classical
  obtain ⟨hne, lower, _⟩ := NoSimplicialVertex h
  by_contra small
  have delta : G.minDegree = 2 := by omega
  obtain ⟨a, amin⟩ := G.exists_minimal_degree_vertex
  obtain ⟨P, t, ha⟩ := DegreeTwoInTurtle h ht (amin.symm.trans delta)
  obtain ⟨v, u, w, b, c, A, _, uw, size, core, da, dv, du, dw, ob, oc, db, dc,
    Na, Nv, Nu, Nw⟩ := TurtleNeighborhoods h t ha
  obtain ⟨Q, t', hb⟩ := DegreeTwoInTurtle h ht db
  obtain ⟨z, s, e, b', c', _, _, se, size', core', _, dz, _, de, _, _, _, _,
    Nb, Nz, Ns, _⟩ := TurtleNeighborhoods h t' hb
  have adj {i j : V} : j ∈ G.neighborFinset i → G.Adj i j := (G.mem_neighborFinset i j).mp
  have mem {i j : V} : G.Adj i j → j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr
  have ub : G.Adj u b := adj (by rw [Nu]; simp)

  -- Orient the second turtle at b. Its other low vertex z cannot be u.
  have sameU : u = s := by
    have hu := mem ub.symm
    rw [Nb, Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu.resolve_left (fun eq ↦ by have := congrArg (fun i ↦ G.degree i) eq; omega)
  subst s
  have sub : Q 3 ⊆ P 3 := by
    intro p hp
    have nb : p ∈ G.neighborFinset u := Ns ▸ Finset.mem_union_right _ hp
    rw [Nu, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at nb
    have dp := (core' p hp).1
    rcases nb with (rfl | rfl) | hc
    · omega
    · omega
    · exact hc
  have sameC : Q 3 = P 3 := Finset.eq_of_subset_of_card_le sub (by omega)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (Q 3).card by omega)
  have hpP : p ∈ P 3 := sameC ▸ hp
  have sameW : e = w := by
    have ne : e ∈ G.neighborFinset p := by rw [(core' p hp).2]; simp
    rw [(core p hpP).2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ne
    rcases ne with (eu | ew) | hc
    · exact (se eu.symm).elim
    · exact ew
    · have := (core e (Finset.mem_of_mem_erase hc)).1
      omega
  subst e
  rw [A] at ob oc
  have bz : G.Adj b z := adj (by rw [Nb]; simp)
  have zw : G.Adj z w := adj (by rw [Nz]; simp)
  have zv : z ≠ v := by
    rintro rfl
    have nb := mem bz.symm
    rw [Nv, Finset.mem_insert, Finset.mem_singleton] at nb
    rcases nb with ba | bw
    · exact ob (Finset.mem_insert.mpr (.inl ba))
    · have := congrArg (fun i ↦ G.degree i) bw
      omega
  have sameLow : z = c := by
    have nz := mem zw.symm
    rw [Nw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at nz
    rcases nz with hvc | hc
    · exact hvc.resolve_left zv
    · have := (core z hc).1
      omega
  subst z

  -- Retract b and c onto the original low pair in the induced graph.
  let S : Set V := {y | y ≠ b ∧ y ≠ c}
  let : Fintype S := @Subtype.fintype V (· ∈ S) (fun i ↦ Classical.propDecidable (i ∈ S)) _
  have aS : a ∈ S := ⟨fun eq ↦ ob (eq ▸ Finset.mem_insert_self _ _),
    fun eq ↦ oc (eq ▸ Finset.mem_insert_self _ _)⟩
  have vlow : v ∈ ({a, v} : Finset V) := by simp
  have vS : v ∈ S := ⟨fun eq ↦ ob (eq ▸ vlow), fun eq ↦ oc (eq ▸ vlow)⟩
  have highS (i : V) (di : G.degree i = 4) : i ∈ S := by
    constructor <;> rintro rfl <;> omega
  let g : Demand S := ⟨fun i ↦ f.val i.val, fun i ↦ f.property i.val⟩
  have lt : Fintype.card S < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun y ↦ y ∈ S) (x := b) (by simp [S])
  obtain ⟨φ, hφ⟩ := h.smaller lt (G.induce S) g (InducedAdmissibleBrooksDemand h.admissible S)
  let r (i : V) : S := if ib : i = b then ⟨a, aS⟩ else if ic : i = c then ⟨v, vS⟩
    else ⟨i, ib, ic⟩
  have rb : (r b).val = a := by simp [r]
  have rc : (r c).val = v := by simp [r, bz.ne.symm]
  have keep (i : V) (hi : i ∈ S) : (r i).val = i := by simp [r, hi.1, hi.2]
  have av : G.Adj a v := adj (by rw [Na]; simp)
  have au : G.Adj a u := adj (by rw [Na]; simp)
  have vw : G.Adj v w := adj (by rw [Nv]; simp)
  have fromB {j : V} (edge : G.Adj b j) : G.Adj (r b).val (r j).val := by
    have nj := mem edge
    rw [Nb, Finset.mem_insert, Finset.mem_singleton] at nj
    rw [rb]
    rcases nj with rfl | rfl
    · rwa [rc]
    · rwa [keep _ (highS _ du)]
  have fromC {j : V} (edge : G.Adj c j) : G.Adj (r c).val (r j).val := by
    have nj := mem edge
    rw [Nz, Finset.mem_insert, Finset.mem_singleton] at nj
    rw [rc]
    rcases nj with rfl | rfl
    · rw [rb]; exact av.symm
    · rwa [keep _ (highS _ dw)]
  have preserves {i j : V} (edge : G.Adj i j) : (G.induce S).Adj (r i) (r j) := by
    by_cases ib : i = b
    · subst i; exact fromB edge
    by_cases ic : i = c
    · subst i; exact fromC edge
    by_cases jb : j = b
    · subst j; exact (fromB edge.symm).symm
    by_cases jc : j = c
    · subst j; exact (fromC edge.symm).symm
    change G.Adj (r i).val (r j).val
    rwa [keep i ⟨ib, ic⟩, keep j ⟨jb, jc⟩]
  apply h.uncolorable
  refine ⟨{ colors := fun i ↦ φ.colors (r i)
            in_unit := fun i ↦ φ.in_unit (r i)
            measurable := fun i ↦ φ.measurable (r i)
            adj_disjoint := fun {_ _} edge ↦ φ.adj_disjoint (preserves edge) }, fun i ↦ ?_⟩
  have sameDeg : G.degree (r i).val = G.degree i := by
    by_cases ib : i = b
    · subst i; rw [rb, da, db]
    by_cases ic : i = c
    · subst i; rw [rc, dv, dc]
    rw [keep i ⟨ib, ic⟩]
  have sameDemand : f.val (r i).val = f.val i := by rw [ht, ht i, sameDeg]
  change (f.val i : ℝ) ≤ MeasureTheory.volume.real (φ.colors (r i))
  rw [← sameDemand]
  exact hφ (r i)
