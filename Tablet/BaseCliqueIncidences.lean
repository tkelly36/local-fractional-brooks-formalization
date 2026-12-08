import Tablet.BaseClique
import Tablet.BaseCliqueNeighbors

open scoped BigOperators Classical

-- [TABLET NODE: BaseCliqueIncidences]
theorem BaseCliqueIncidences {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : Finset V} (hK : BaseClique G K) :
    let (A, U) := BaseCliqueNeighbors G K
    let δ := G.minDegree
    let ℓ := δ + 1 - K.card - A.card
    K.card + A.card ≤ δ + 1 ∧
      (∀ v ∈ K, (U.filter fun u ↦ G.Adj v u).card = ℓ) ∧
      (∀ u ∈ U, 1 ≤ (K.filter fun v ↦ G.Adj u v).card ∧
        (K.filter fun v ↦ G.Adj u v).card ≤ K.card - 1) ∧
      (∑ u ∈ U, (K.filter fun v ↦ G.Adj u v).card) = ℓ * K.card := by
-- BODY
  classical
  let A := (BaseCliqueNeighbors G K).1
  let U := (BaseCliqueNeighbors G K).2
  let ℓ := G.minDegree + 1 - K.card - A.card
  have memA (u : V) : u ∈ A ↔ u ∉ K ∧ ∀ w ∈ K, G.Adj u w := by
    simp [A, BaseCliqueNeighbors]
  have memU (u : V) : u ∈ U ↔ u ∉ K ∧ (∃ w ∈ K, G.Adj u w) ∧
      ∃ w ∈ K, ¬G.Adj u w := by
    simp [U, BaseCliqueNeighbors]
  have degreeCount (v : V) (hv : v ∈ K) :
      G.minDegree + 1 = K.card + A.card + (U.filter (G.Adj v)).card := by
    have partition : G.neighborFinset v = K.erase v ∪ A ∪ U.filter (G.Adj v) := by
      ext u
      simp only [G.mem_neighborFinset, Finset.mem_union, Finset.mem_erase, Finset.mem_filter]
      constructor
      · intro h
        by_cases hu : u ∈ K
        · exact Or.inl (Or.inl ⟨h.ne.symm, hu⟩)
        by_cases hall : ∀ w ∈ K, G.Adj u w
        · exact Or.inl (Or.inr ((memA u).2 ⟨hu, hall⟩))
        push Not at hall
        exact Or.inr ⟨(memU u).2 ⟨hu, ⟨v, hv, h.symm⟩, hall⟩, h⟩
      · rintro ((⟨hne, hu⟩ | ha) | ⟨_, h⟩)
        · exact hK.clique hv hu hne.symm
        · exact ((memA u).1 ha).2 v hv |>.symm
        · exact h
    have d₁ : Disjoint (K.erase v) A := by
      refine Finset.disjoint_left.mpr fun u hu ha ↦ ?_
      exact ((memA u).1 ha).1 (Finset.mem_of_mem_erase hu)
    have d₂ : Disjoint (K.erase v ∪ A) (U.filter (G.Adj v)) := by
      refine Finset.disjoint_left.mpr fun u hu huf ↦ ?_
      obtain ⟨hout, _, w, hw, hn⟩ := (memU u).1 (Finset.mem_filter.mp huf).1
      rcases Finset.mem_union.mp hu with hk | ha
      · exact hout (Finset.mem_of_mem_erase hk)
      · exact hn (((memA u).1 ha).2 w hw)
    have hc := congrArg Finset.card partition
    rw [G.card_neighborFinset_eq_degree, hK.degree_eq v hv, Finset.card_union_of_disjoint d₂,
      Finset.card_union_of_disjoint d₁] at hc
    have he := Finset.card_erase_add_one hv
    omega
  have uniform (v : V) (hv : v ∈ K) : (U.filter (G.Adj v)).card = ℓ := by
    have := degreeCount v hv
    dsimp only [ℓ]
    omega
  refine ⟨?_, uniform, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hK.nonempty
    exact (degreeCount v hv) ▸ Nat.le_add_right _ _
  · intro u hu
    obtain ⟨_, ⟨v, hv, huv⟩, w, hw, huw⟩ := (memU u).1 hu
    refine ⟨Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩⟩, ?_⟩
    have hlt : (K.filter (G.Adj u)).card < K.card := by
      apply Finset.card_lt_card
      exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
        ⟨w, hw, fun h ↦ huw (Finset.mem_filter.mp h).2⟩
    exact Nat.le_sub_one_of_lt hlt
  · change ∑ u ∈ U, (K.filter (G.Adj u)).card = ℓ * K.card
    calc
      _ = ∑ u ∈ U, ∑ v ∈ K, if G.Adj u v then 1 else 0 := by simp
      _ = ∑ v ∈ K, ∑ u ∈ U, if G.Adj u v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ K, ℓ := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp only [G.adj_comm _ v, Finset.sum_boole, Nat.cast_id]
        exact uniform v hv
      _ = ℓ * K.card := by simp [Nat.mul_comm]
