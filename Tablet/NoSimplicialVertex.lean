import Tablet.ClosedNeighborhoodDemand

open scoped Classical

-- [TABLET NODE: NoSimplicialVertex]
theorem NoSimplicialVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) :
    Nonempty V ∧ 2 ≤ G.minDegree ∧
      ∀ v, ¬ G.IsClique (insert v (G.neighborSet v)) := by
-- BODY
  classical
  have hV : Nonempty V := by
    by_contra hEmpty
    let φ : FractionalColoring G :=
      { colors := fun _ => ∅
        in_unit := fun _ => Set.empty_subset _
        measurable := fun _ => MeasurableSet.empty.nullMeasurableSet
        adj_disjoint := by
          intro u v huv
          simp }
    exact h.uncolorable ⟨φ, fun v => (hEmpty ⟨v⟩).elim⟩
  have hNotClique (v : V) : ¬ G.IsClique (insert v (G.neighborSet v)) := by
    intro hClique
    have hFinsetClique : G.IsClique ((insert v (G.neighborFinset v) : Finset V) : Set V) := by
      rwa [Finset.coe_insert, G.coe_neighborFinset]
    have hSum := h.admissible.2 _ hFinsetClique
    rw [Finset.sum_insert (G.notMem_neighborFinset_self v)] at hSum
    exact (not_lt_of_ge hSum) (ClosedNeighborhoodDemand h v)
  refine ⟨hV, G.le_minDegree_of_forall_le_degree 2 ?_, hNotClique⟩
  intro v
  by_contra hDeg
  have hCard : (G.neighborFinset v).card ≤ 1 := by
    rw [G.card_neighborFinset_eq_degree]
    exact Nat.le_of_lt_succ (lt_of_not_ge hDeg)
  have hSub := Finset.card_le_one_iff_subsingleton.mp hCard
  rw [G.coe_neighborFinset] at hSub
  exact hNotClique v ((SimpleGraph.IsClique.of_subsingleton hSub).insert fun _ hw _ => hw)
