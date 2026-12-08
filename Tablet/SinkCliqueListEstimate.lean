import Tablet.AvailablePalette

open MeasureTheory
open scoped Classical

-- [TABLET NODE: SinkCliqueListEstimate]
theorem SinkCliqueListEstimate {V : Type*} [Fintype V] {G : SimpleGraph V}
    (K : Finset V) (hK : G.IsClique (K : Set V)) (v : V) (hv : v ∈ K)
    (d : ℕ) (hd : G.degree v = d)
    (hnb : ∀ y, G.Adj v y → y ∉ K → d ≤ G.degree y)
    (u w : V) (hu : u ∉ K) (hw : w ∉ K) (hne : u ≠ w)
    (hau : G.Adj v u) (haw : G.Adj v w)
    (θ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hθ : ∀ x, volume.real (θ.colors x) = 1 / ((G.degree x.val : ℝ) + 1 / 2))
    (C : Set ℝ) (_hm : NullMeasurableSet C volume)
    (hC : C ⊆ θ.colors ⟨u, hu⟩ ∩ θ.colors ⟨w, hw⟩) :
    ((K.card : ℝ) + 3 / 2) / ((d : ℝ) + 1 / 2) -
      1 / ((G.degree u : ℝ) + 1 / 2) - 1 / ((G.degree w : ℝ) + 1 / 2) + volume.real C ≤
        volume.real (AvailablePalette θ v) := by
-- BODY
  classical
  let N := G.neighborFinset v
  let T := ((N \ K).erase u).erase w
  have memT (y : V) : y ∈ T ↔ y ≠ w ∧ y ≠ u ∧ G.Adj v y ∧ y ∉ K := by
    simp [T, N]
  have cardT : T.card + K.card + 1 = d := by
    as_aux_lemma =>
      have hi : N ∩ K = K.erase v := by
        ext y
        simp only [N, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨h.1.ne', h.2⟩, fun h ↦ ⟨hK hv h.2 h.1.symm, h.2⟩⟩
      have he := Finset.card_sdiff_add_card_inter N K
      rw [hi] at he
      have heu := Finset.card_erase_add_one (a := u) (s := N \ K)
        (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v u).mpr hau, hu⟩)
      have hew := Finset.card_erase_add_one (a := w) (s := (N \ K).erase u)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr haw, hw⟩⟩)
      have hev := Finset.card_erase_add_one hv
      have hN : N.card = d := (G.card_neighborFinset_eq_degree v).trans hd
      dsimp only [T]
      omega
  let P (y : V) := if hy : y ∉ K then θ.colors ⟨y, hy⟩ else ∅
  have unit (y : V) : P y ⊆ Set.Icc 0 1 := by
    dsimp only [P]
    split
    · exact θ.in_unit _
    · exact Set.empty_subset _
  have fin {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) : volume A ≠ ⊤ :=
    measure_ne_top_of_subset hA (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hpair : volume.real (P u ∪ P w) + volume.real C ≤
      1 / ((G.degree u : ℝ) + 1 / 2) + 1 / ((G.degree w : ℝ) + 1 / 2) := by
    have sub : C ⊆ P u ∩ P w := by simpa [P, hu, hw] using hC
    have meas : NullMeasurableSet (P w) volume := by simpa [P, hw] using θ.measurable ⟨w, hw⟩
    have add := measureReal_union_add_inter₀ (s := P u) meas (fin (unit u)) (fin (unit w))
    have le := measureReal_mono sub (fin (Set.inter_subset_left.trans (unit u)))
    calc
      _ ≤ volume.real (P u ∪ P w) + volume.real (P u ∩ P w) := add_le_add le_rfl le
      _ = volume.real (P u) + volume.real (P w) := add
      _ = _ := by simp only [P, dif_pos hu, dif_pos hw, hθ]
  let R := ⋃ y ∈ T, P y
  have hD : 0 < (d : ℝ) + 1 / 2 := by positivity
  have hrest : volume.real R ≤ (T.card : ℝ) / ((d : ℝ) + 1 / 2) := by
    calc
      _ ≤ ∑ y ∈ T, volume.real (P y) := measureReal_biUnion_finset_le T P
      _ ≤ ∑ _y ∈ T, 1 / ((d : ℝ) + 1 / 2) := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨_, _, ha, hk⟩ := (memT y).1 hy
        simp only [P, dif_pos hk, hθ]
        apply one_div_le_one_div_of_le hD
        exact add_le_add (by exact_mod_cast hnb y ha hk) le_rfl
      _ = _ := by simp [div_eq_mul_inv]
  let seen := ⋃ x : ((K : Set V)ᶜ : Set V), ⋃ (_ : G.Adj v x.val), θ.colors x
  have seen_sub : seen ⊆ (P u ∪ P w) ∪ R := by
    apply Set.iUnion_subset
    intro x
    apply Set.iUnion_subset
    intro ha
    have hk : x.val ∉ K := x.property
    rw [show θ.colors x = P x.val by simp [P, hk]]
    by_cases eu : x.val = u
    · rw [eu]
      exact Set.subset_union_left.trans Set.subset_union_left
    by_cases ew : x.val = w
    · rw [ew]
      exact Set.subset_union_right.trans Set.subset_union_left
    exact (Set.subset_iUnion₂_of_subset x.val ((memT x.val).2 ⟨ew, eu, ha, hk⟩)
      (fun _ hx ↦ hx) : P x.val ⊆ R).trans Set.subset_union_right
  have hunit : (P u ∪ P w) ∪ R ⊆ Set.Icc 0 1 :=
    Set.union_subset (Set.union_subset (unit u) (unit w))
      (Set.iUnion_subset fun y ↦ Set.iUnion_subset fun _ ↦ unit y)
  have hseen := (measureReal_mono seen_sub (fin hunit)).trans (measureReal_union_le _ _)
  have hlist := le_measureReal_sdiff (μ := volume) (s₁ := Set.Icc (0 : ℝ) 1)
    (fin (seen_sub.trans hunit))
  rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero] at hlist
  change 1 - volume.real seen ≤ volume.real (AvailablePalette θ v) at hlist
  have hc : (T.card : ℝ) + K.card + 1 = d := by exact_mod_cast cardT
  have hid : ((K.card : ℝ) + 3 / 2) / ((d : ℝ) + 1 / 2) +
      (T.card : ℝ) / ((d : ℝ) + 1 / 2) = 1 := by
    rw [← add_div, div_eq_iff hD.ne']
    linarith only [hc]
  linarith only [hid, hlist, hseen, hpair, hrest]
