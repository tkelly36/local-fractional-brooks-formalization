import Tablet.NoSimplicialVertex

open scoped Classical

-- [TABLET NODE: TightBrooksCounterexample]
theorem TightBrooksCounterexample {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) :
    ∃ g : Demand V, (∀ v, g.val v = 1 / ((G.degree v : ℚ) + 1 / 2)) ∧
      MinimumBrooksCounterexample G g := by
-- BODY
  classical
  obtain ⟨_, hmin, hnotClique⟩ := NoSimplicialVertex h
  let g : Demand V := ⟨fun v => 1 / ((G.degree v : ℚ) + 1 / 2), by
    intro v
    have hdeg : (2 : ℚ) ≤ (G.degree v : ℚ) := by
      exact_mod_cast hmin.trans (G.minDegree_le_degree v)
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
    linarith⟩
  refine ⟨g, fun _ => rfl, ?_⟩
  refine ⟨⟨fun _ => le_rfl, ?_⟩, ?_, h.smaller⟩
  · intro K hK
    have hcard (v : V) (hv : v ∈ K) : K.card ≤ G.degree v := by
      have hproper : K ⊂ insert v (G.neighborFinset v) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro w hw
          by_cases heq : w = v
          · exact Finset.mem_insert.mpr (Or.inl heq)
          · exact Finset.mem_insert.mpr (Or.inr ((G.mem_neighborFinset v w).mpr
              (hK (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hw) (fun hvw => heq hvw.symm))))
        · intro heq
          apply hnotClique v
          rwa [heq, Finset.coe_insert, G.coe_neighborFinset] at hK
      have hlt := Finset.card_lt_card hproper
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
        G.card_neighborFinset_eq_degree] at hlt
      exact Nat.le_of_lt_succ hlt
    calc
      (∑ v ∈ K, g.val v) ≤ ∑ _v ∈ K, 1 / ((K.card : ℚ) + 1 / 2) := by
        refine Finset.sum_le_sum fun v hv => one_div_le_one_div_of_le (by positivity) ?_
        exact add_le_add (Nat.cast_le.mpr (hcard v hv)) le_rfl
      _ = (K.card : ℚ) / ((K.card : ℚ) + 1 / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        simp
  · rintro ⟨φ, hφ⟩
    exact h.uncolorable ⟨φ, fun v => (Rat.cast_le.mpr (h.admissible.1 v)).trans (hφ v)⟩
