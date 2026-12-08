import Tablet.BaseCliqueIncidences
import Tablet.BaseCliqueSize
import Tablet.BaseCliqueThroughVertex
import Tablet.SmallLowDegreePalette
import Tablet.SinkCliqueOverlap
import Tablet.MinimumNeighborDegree
import Tablet.IdentifiedEndpointPalette

open scoped Classical

-- [TABLET NODE: BaseCliqueOutsidePositive]
theorem BaseCliqueOutsidePositive {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) :
    0 < G.minDegree + 1 - K.card - (BaseCliqueNeighbors G K).1.card := by
-- BODY
  classical
  let A := (BaseCliqueNeighbors G K).1
  have memA (x : V) : x ∈ A ↔ x ∉ K ∧ ∀ y ∈ K, G.Adj x y := by
    simp [A, BaseCliqueNeighbors]
  by_contra hzero
  change ¬ 0 < G.minDegree + 1 - K.card - A.card at hzero
  have hc : K.card + A.card ≤ G.minDegree + 1 := (BaseCliqueIncidences hK).1
  have eqc : K.card + A.card = G.minDegree + 1 := by omega
  obtain ⟨v, hv⟩ := hK.nonempty
  have dv := hK.degree_eq v hv
  have closedN : K ∪ A = insert v (G.neighborFinset v) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · by_cases he : v = y
        · simp [he]
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr (hK.clique hv hy he))
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr (((memA y).mp hy).2 v hv).symm)
    · have dis : Disjoint K A := Finset.disjoint_left.mpr fun x hx ha ↦ ((memA x).mp ha).1 hx
      rw [Finset.card_union_of_disjoint dis, eqc,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v), G.card_neighborFinset_eq_degree, dv]
  have bad : ¬G.IsClique (A : Set V) := by
    intro good
    apply (NoSimplicialVertex h).2.2 v
    rw [← G.coe_neighborFinset, ← Finset.coe_insert, ← closedN]
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hK.clique ha hb hab
    · exact (((memA b).mp hb).2 a ha).symm
    · exact ((memA a).mp ha).2 b hb
    · exact good ha hb hab
  change ¬∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b at bad
  push Not at bad
  obtain ⟨u, hu, w, hw, hne, hnad⟩ := bad
  have hAsize := Finset.one_lt_card.mpr ⟨u, hu, w, hw, hne⟩
  have hksmall : K.card ≤ G.minDegree - 1 := by omega
  have hklarge := (BaseCliqueSize h hK).2
  let S := (↑(insert u (insert w K)) : Set V)ᶜ
  let : Fintype S := Fintype.ofFinite S
  have missed (y : S) : y.val ∉ K := fun hy ↦ y.property
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))
  let N (x : V) := Finset.univ.filter (fun y : S ↦ G.Adj x y.val)
  have count (x : V) (hx : x ∈ A) : (N x).card + K.card ≤ G.degree x := by
    let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
    have dis : Disjoint ((N x).map e) K := by
      refine Finset.disjoint_left.mpr ?_
      intro y hy
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
      exact missed z
    have sub : (N x).map e ∪ K ⊆ G.neighborFinset x := by
      intro y hy
      apply (G.mem_neighborFinset _ _).mpr
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
        exact (Finset.mem_filter.mp hz).2
      · exact ((memA x).mp hx).2 y hy
    simpa only [Finset.card_union_of_disjoint dis, Finset.card_map, G.card_neighborFinset_eq_degree]
      using Finset.card_le_card sub
  let M : ℚ := G.degree u + (G.degree w : ℚ) - 2 * K.card + 1/2
  have hM : ((Finset.univ.filter (fun y : S ↦ G.Adj u y.val ∨ G.Adj w y.val)).card : ℚ) + 1/2 ≤ M := by
    rw [Finset.filter_or]
    have cU := count u hu
    have cW := count w hw
    have cB := Finset.card_union_le (N u) (N w)
    have c : ((N u ∪ N w).card : ℚ) + 2 * (K.card : ℚ) ≤ (G.degree u : ℚ) + G.degree w := by
      exact_mod_cast (show (N u ∪ N w).card + 2 * K.card ≤ G.degree u + G.degree w by omega)
    change ((N u ∪ N w).card : ℚ) + 1/2 ≤ _
    dsimp only [M]
    linarith only [c]
  obtain ⟨φ, hφ, C, _, hC, hmC⟩ :=
    IdentifiedEndpointPalette h S u w hne hnad (by simp [S]) (by simp [S]) M hM
  have minK : (insert v (G.neighborFinset v)).filter (fun y ↦ G.degree y = G.degree v) = K := by
    rw [dv, Finset.filter_insert, if_pos dv]
    exact ((BaseCliqueThroughVertex h dv).2 K hK hv).symm
  have list (x : V) (hx : x ∈ A) :
      (f.val x : ℝ) ≤ MeasureTheory.volume.real (AvailablePalette φ x) := by
    as_aux_lemma =>
      have adj := (((memA x).mp hx).2 v hv).symm
      have hstrict : G.degree v < G.degree x := by
        apply lt_of_le_of_ne (dv ▸ G.minDegree_le_degree x)
        intro he
        apply ((memA x).mp hx).1
        rw [← minK]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr adj), he.symm⟩
      have deg := (MinimumNeighborDegree h v x dv adj).2 hstrict
      rw [minK, dv] at deg
      have pal := SmallLowDegreePalette G.minDegree (G.minDegree+1) K.card (G.degree x)
        (NoSimplicialVertex h).2.1 le_rfl hklarge hksmall (dv ▸ hstrict)
        (by
          push_cast
          rw [show (G.minDegree : ℚ) + 1 + 1/2 = G.minDegree + 3/2 by ring,
            show (G.minDegree : ℚ) + 1 - 1/2 = G.minDegree + 1/2 by ring]
          exact deg.le)
      have palR := (Rat.cast_nonneg (K := ℝ)).mpr pal
      push_cast at palR
      let D : ℝ := (G.minDegree : ℝ) + 1/2
      have posD : 0 < D := by dsimp [D]; positivity
      have fR (y : V) : (f.val y : ℝ) = 1 / ((G.degree y : ℝ) + 1/2) := by
        rw [ht]; push_cast; rfl
      have small (y : S) : MeasureTheory.volume.real (φ.colors y) ≤ 1 / D := by
        rw [hφ, fR]
        exact one_div_le_one_div_of_le posD
          (add_le_add (Nat.cast_le.mpr (G.minDegree_le_degree _)) le_rfl)
      have sum : (N x).sum (fun y ↦ MeasureTheory.volume.real (φ.colors y)) ≤ (N x).card / D := by
        simpa only [nsmul_eq_mul, mul_one_div] using Finset.sum_le_card_nsmul (N x) _ (1/D)
          (fun y _ ↦ small y)
      have ct : ((N x).card : ℝ) + K.card ≤ G.degree x := by exact_mod_cast count x hx
      have loss : ((N x).card : ℝ) / D ≤ ((G.degree x : ℝ) - K.card) / D :=
        div_le_div_of_nonneg_right (by linarith only [ct]) posD.le
      have available := (AvailablePaletteMeasure φ x).2
      change 1 - (N x).sum (fun y ↦ MeasureTheory.volume.real (φ.colors y)) ≤ _ at available
      change 0 ≤ 1 - ((G.degree x : ℝ) - K.card) / D - 1 / ((G.degree x : ℝ) + 1/2) at palR
      rw [fR]
      linarith only [loss, sum, palR, available]
  have sink := SinkCliqueOverlap h ht K hK.clique G.minDegree hK.degree_eq
    (fun _ _ y _ _ ↦ G.minDegree_le_degree y) u w hne hnad ((memA u).mp hu).2
    ((memA w).mp hw).2 φ hφ (list u hu) (list w hw)
  have finiteMass : MeasureTheory.volume (AvailablePalette φ u ∩ AvailablePalette φ w) ≠ ⊤ :=
    MeasureTheory.measure_ne_top_of_subset (Set.inter_subset_left.trans
      (Set.sdiff_subset : AvailablePalette φ u ⊆ Set.Icc 0 1))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have cmp := MeasureTheory.measureReal_mono hC finiteMass
  rw [hmC] at cmp
  have posM : 0 < (M : ℝ) := by
    have p : 0 < M := lt_of_lt_of_le (by positivity) hM
    exact_mod_cast p
  have bound : (M : ℝ) ≤ (G.degree u : ℝ) + G.degree w - G.minDegree - 1/2 := by
    dsimp only [M]
    push_cast
    have hk : (G.minDegree : ℝ) + 1 ≤ 2 * (K.card : ℝ) := by exact_mod_cast hklarge
    linarith only [hk]
  exact (not_lt_of_ge (div_le_div_of_nonneg_left (by norm_num) posM
    (bound.trans (le_max_left _ _)))) (cmp.trans_lt sink)
