import Tablet.OvercoloringDemand
import Tablet.NoSimplicialVertex
import Tablet.BaseClique
import Tablet.TrimFractionalColoring

open MeasureTheory
open scoped Classical

-- [TABLET NODE: BaseCliqueOvercoloring]
theorem BaseCliqueOvercoloring {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) {K : Finset V} (hK : BaseClique G K) :
    let S := (K : Set V)ᶜ
    let H := G.induce S
    (∀ u : S, f.val u.val ≤ OvercoloringDemand H u ∧
      1 / ((H.degree u : ℚ) + 1) ≤ OvercoloringDemand H u) ∧
    ∃ ψ : FractionalColoring H, ∀ u, volume.real (ψ.colors u) = (OvercoloringDemand H u : ℝ) := by
-- BODY
  classical
  intro S H
  let cliques {W : Type _} [Fintype W] (J : SimpleGraph W) (v : W) :=
    Finset.univ.filter (fun Q : Finset W ↦ v ∈ Q ∧ J.IsClique (Q : Set W))
  have mem_cliques {W : Type _} [Fintype W] (J : SimpleGraph W) (v : W) (Q : Finset W) :
      Q ∈ cliques J v ↔ v ∈ Q ∧ J.IsClique (Q : Set W) := Finset.mem_filter_univ Q
  let ω (u : S) := (cliques H u).sup Finset.card
  let D (u : S) := max (ω u : ℚ) ((H.degree u : ℚ) + 1 / 2)
  have hformula (u : S) : OvercoloringDemand H u = 1 / D u := rfl
  have hcard (Q : Finset S) (hQ : H.IsClique (Q : Set S)) (u : S) (hu : u ∈ Q) :
      Q.card ≤ ω u :=
    Finset.le_sup (f := Finset.card) ((mem_cliques H u Q).mpr ⟨hu, hQ⟩)
  have hD (u : S) : 1 ≤ D u := by
    have hω : 1 ≤ ω u := by
      simpa using hcard {u} (by simp) u (Finset.mem_singleton_self u)
    exact le_trans (by exact_mod_cast hω : (1 : ℚ) ≤ ω u) (le_max_left ..)
  have hpos (u : S) : 0 < D u := lt_of_lt_of_le zero_lt_one (hD u)
  let g : Demand S := ⟨OvercoloringDemand H, fun u ↦ by
    rw [hformula]
    exact ⟨one_div_nonneg.mpr (hpos u).le, (one_div_le_one_div_of_le zero_lt_one (hD u)).trans_eq
      (one_div_one : (1 : ℚ) / 1 = 1)⟩⟩
  have hg : AdmissibleBrooksDemand H g := by
    constructor
    · intro u
      change 1 / D u ≤ _
      exact one_div_le_one_div_of_le (by positivity) (le_max_right ..)
    · intro Q hQ
      rcases Q.eq_empty_or_nonempty with rfl | hne
      · simp
      have hqpos : (0 : ℚ) < Q.card := by exact_mod_cast hne.card_pos
      calc
        ∑ u ∈ Q, g.val u ≤ ∑ _u ∈ Q, 1 / (Q.card : ℚ) := by
          apply Finset.sum_le_sum
          intro u hu
          change 1 / D u ≤ _
          exact one_div_le_one_div_of_le hqpos
            ((Nat.cast_le.mpr (hcard Q hQ u hu)).trans (le_max_left ..))
        _ = 1 := by simp [nsmul_eq_mul, ne_of_gt hqpos]
  obtain ⟨k, hk⟩ := hK.nonempty
  have hsmall : Fintype.card S < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun v ↦ v ∈ S) (x := k) (by simpa [S] using hk)
  obtain ⟨φ, hφ⟩ := h.smaller hsmall H g hg
  obtain ⟨ψ, hψ⟩ := TrimFractionalColoring g φ hφ
  refine ⟨?_, ψ, fun u ↦ (hψ u).2⟩
  intro u
  have hclosed {W : Type _} [DecidableEq W] (J : SimpleGraph W) (v : W)
      [Fintype (J.neighborSet v)] (Q : Finset W) (hv : v ∈ Q) (hQ : J.IsClique (Q : Set W)) :
      Q ⊆ insert v (J.neighborFinset v) := by
    intro w hw
    by_cases he : w = v
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr ((J.mem_neighborFinset v w).mpr (hQ hv hw (Ne.symm he))))
  have hωH : ω u ≤ H.degree u + 1 := by
    apply Finset.sup_le
    intro Q hmem
    obtain ⟨hu, hQ⟩ := (mem_cliques H u Q).mp hmem
    simpa only [Finset.card_insert_of_notMem (H.notMem_neighborFinset_self u),
      H.card_neighborFinset_eq_degree] using Finset.card_le_card (hclosed H u Q hu hQ)
  have hωG : ω u ≤ G.degree u.val := by
    apply Finset.sup_le
    intro Q hmem
    obtain ⟨hu, hQ⟩ := (mem_cliques H u Q).mp hmem
    let e := Function.Embedding.subtype (· ∈ S)
    have hmap : G.IsClique (Q.map e : Set V) := by
      rw [Finset.coe_map]
      exact SimpleGraph.isClique_induce_iff.mp hQ
    have hsub := hclosed G u.val (Q.map e) (Finset.mem_map.mpr ⟨u, hu, rfl⟩) hmap
    have hne : Q.map e ≠ insert u.val (G.neighborFinset u.val) := by
      intro he
      rw [he, Finset.coe_insert, G.coe_neighborFinset] at hmap
      exact (NoSimplicialVertex h).2.2 u.val hmap
    have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne hsub hne)
    simpa only [Finset.card_map, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u.val),
      G.card_neighborFinset_eq_degree, Nat.lt_succ_iff] using hlt
  have hdeg : H.degree u ≤ G.degree u.val := (SimpleGraph.Copy.induce G S).degree_le u
  rw [hformula]
  constructor
  · apply (h.admissible.1 u.val).trans
    apply one_div_le_one_div_of_le (hpos u)
    have hcast : (ω u : ℚ) ≤ G.degree u.val := Nat.cast_le.mpr hωG
    exact max_le (by linarith)
      (add_le_add (Nat.cast_le.mpr hdeg) le_rfl)
  · apply one_div_le_one_div_of_le (hpos u)
    exact max_le (by exact_mod_cast hωH) (by linarith)
