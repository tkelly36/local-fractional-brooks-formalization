import Tablet.BaseCliqueThroughVertex

open MeasureTheory
open scoped Classical

-- [TABLET NODE: BaseCliqueOutsideNeighborMass]
lemma BaseCliqueOutsideNeighborMass {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ w, f.val w = 1 / ((G.degree w : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) (φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hφ : ∀ u, volume.real (φ.colors u) = (f.val u.val : ℝ)) {v : V} (hv : v ∈ K) :
    let N := Finset.univ.filter (fun w : ((K : Set V)ᶜ : Set V) ↦ G.Adj v w.val)
    N.card + K.card = G.minDegree + 1 ∧
      N.sum (fun w ↦ volume.real (φ.colors w)) ≤ N.card / ((G.minDegree : ℝ) + 3 / 2) := by
-- BODY
  classical
  let S : Set V := (K : Set V)ᶜ
  let N := Finset.univ.filter (fun w : S ↦ G.Adj v w.val)
  constructor
  · let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
    have hd : Disjoint (N.map e) (K.erase v) := by
      apply Finset.disjoint_left.mpr
      intro w hw hwK
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hw
      exact z.property (Finset.mem_erase.mp hwK).2
    have heq : N.map e ∪ K.erase v = G.neighborFinset v := by
      ext w
      rw [Finset.mem_union, G.mem_neighborFinset]
      constructor
      · rintro (hw | hw)
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hw
          exact (Finset.mem_filter.mp hz).2
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
          exact hK.clique hv hmem hne.symm
      · intro hw
        by_cases hwK : w ∈ K
        · exact Or.inr (Finset.mem_erase.mpr ⟨hw.ne.symm, hwK⟩)
        · exact Or.inl (Finset.mem_map.mpr ⟨⟨w, hwK⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩)
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint hd, Finset.card_map,
      G.card_neighborFinset_eq_degree, hK.degree_eq v hv] at hc
    have he := Finset.card_erase_add_one hv
    change N.card + K.card = G.minDegree + 1
    omega
  · rw [← mul_one_div]
    apply (Finset.sum_le_card_nsmul N _ _ ?_).trans_eq (nsmul_eq_mul ..)
    intro w hw
    have hne : G.degree w.val ≠ G.minDegree := by
      intro he
      apply w.property
      change w.val ∈ K
      rw [(BaseCliqueThroughVertex h (hK.degree_eq v hv)).2 K hK hv]
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset v _).mpr (Finset.mem_filter.mp hw).2, he⟩)
    have hdeg : G.minDegree + 1 ≤ G.degree w.val :=
      lt_of_le_of_ne (G.minDegree_le_degree _) hne.symm
    have hreal : (G.minDegree : ℝ) + 1 ≤ (G.degree w.val : ℝ) := by exact_mod_cast hdeg
    rw [hφ, ht]
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [hreal]
