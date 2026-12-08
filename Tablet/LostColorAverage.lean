import Tablet.LostPalettesDisjoint
import Tablet.BaseCliqueOvercoloring
import Tablet.ExistsOptimizedReduction
import Tablet.BaseCliqueIncidences
import Tablet.BaseCliqueThroughVertex
import Tablet.LostMassListBound

open scoped BigOperators Classical

-- [TABLET NODE: LostColorAverage]
theorem LostColorAverage {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) :
    let (A, U) := BaseCliqueNeighbors G K
    let k : ℚ := K.card
    let a : ℚ := (G.minDegree : ℚ) + 1 / 2
    let ℓ : ℚ := ((G.minDegree + 1 - K.card - A.card : ℕ) : ℚ)
    (ℓ + 1 / 2) / (a + 1) - k / ((a + 1) * a) <
      ∑ u ∈ U,
        let x : ℚ := (K.filter fun v ↦ G.Adj u v).card
        let d : ℚ := G.degree u
        (x * (d + 1 / 2 - k) + k / 2) / (k * (d + 1 / 2) * (d + 1 - x)) := by
-- BODY
  classical
  let A := (BaseCliqueNeighbors G K).1
  let U := (BaseCliqueNeighbors G K).2
  let k : ℚ := K.card
  let a := (G.minDegree : ℚ) + 1 / 2
  let ℓ : ℚ := (G.minDegree + 1 - K.card - A.card : ℕ)
  let q := (ℓ + 1 / 2) / (a + 1) - k / ((a + 1) * a)
  let x (u : V) : ℚ := (K.filter (G.Adj u)).card
  let d (u : V) : ℚ := G.degree u
  change q < ∑ u ∈ U, (x u * (d u + 1 / 2 - k) + k / 2) /
    (k * (d u + 1 / 2) * (d u + 1 - x u))
  let S := (K : Set V)ᶜ
  let H := G.induce S
  let g : Demand S := ⟨fun u ↦ f.val u.val, fun u ↦ f.property u.val⟩
  let over (u : V) : ℚ := if hu : u ∈ S then OvercoloringDemand H ⟨u, hu⟩ else 0
  have over_val (u : S) : over u.val = OvercoloringDemand H u := dif_pos u.property
  obtain ⟨hdom, ψ, hψ⟩ := BaseCliqueOvercoloring h hK
  obtain ⟨φ, hopt⟩ := ExistsOptimizedReduction g ψ (fun u ↦ by
    rw [hψ]; exact Rat.cast_le.mpr (hdom u).1)
  have hdef := (BaseCliqueListDeficit h ht hK φ hopt.exact_mass).2
  have memA (u : V) : u ∈ A ↔ u ∉ K ∧ ∀ w ∈ K, G.Adj u w := by
    simp [A, BaseCliqueNeighbors]
  have memU (u : V) : u ∈ U ↔ u ∉ K ∧ (∃ w ∈ K, G.Adj u w) ∧
      ∃ w ∈ K, ¬G.Adj u w := by
    simp [U, BaseCliqueNeighbors]
  let near (v : V) := U.filter (fun u ↦ G.Adj u v)
  let far (v : V) := U.filter (fun u ↦ ¬G.Adj u v)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : 0 < a + 1 := by positivity
  have hk : 0 < k := Nat.cast_pos.mpr hK.nonempty.card_pos
  have hcount : K.card + A.card ≤ G.minDegree + 1 := (BaseCliqueIncidences hK).1
  have hcardA : (A.card : ℚ) = a + 1 / 2 - k - ℓ := by
    have hc : A.card + K.card + (G.minDegree + 1 - K.card - A.card) = G.minDegree + 1 := by
      omega
    have hh : (A.card : ℚ) + k + ℓ = (G.minDegree : ℚ) + 1 := by
      dsimp only [k, ℓ]; exact_mod_cast hc
    dsimp only [a]
    linarith only [hh]
  have hq : q = 1 - k / a - (A.card : ℚ) / (a + 1) := by
    rw [hcardA]
    dsimp only [q]
    field_simp [ha.ne', ha'.ne']
    ring
  -- An outside vertex complete to K has degree at least delta + 1.
  have hA : ∑ u ∈ A, f.val u ≤ (A.card : ℚ) / (a + 1) := by
    obtain ⟨v, hv⟩ := hK.nonempty
    have hb (u : V) (hu : u ∈ A) : f.val u ≤ 1 / (a + 1) := by
      obtain ⟨hout, hall⟩ := (memA u).mp hu
      have hne : G.degree u ≠ G.minDegree := by
        intro he
        apply hout
        rw [(BaseCliqueThroughVertex h (hK.degree_eq v hv)).2 K hK hv]
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨(G.mem_neighborFinset v u).mpr (hall v hv).symm, he⟩)
      have hlt := lt_of_le_of_ne (G.minDegree_le_degree u) hne.symm
      have hh : (G.minDegree : ℚ) + 1 ≤ (G.degree u : ℚ) := by exact_mod_cast hlt
      rw [ht]
      apply one_div_le_one_div_of_le ha'
      dsimp only [a]
      linarith only [hh]
    simpa only [nsmul_eq_mul, div_eq_mul_inv, one_mul] using
      Finset.sum_le_card_nsmul A f.val _ hb

  have row (v : V) (hv : v ∈ K) :
      q < (∑ u ∈ U, f.val u) - ∑ u ∈ far v, over u := by
    as_aux_lemma =>
      let N := Finset.univ.filter (fun u : S ↦ G.Adj v u.val)
      let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
      have partition : N.map e = A ∪ near v := by
        ext u
        rw [Finset.mem_map, Finset.mem_union]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hadj := (Finset.mem_filter.mp hw).2.symm
          by_cases hall : ∀ z ∈ K, G.Adj w.val z
          · exact Or.inl ((memA _).2 ⟨w.property, hall⟩)
          · push Not at hall
            exact Or.inr (Finset.mem_filter.mpr
              ⟨(memU _).2 ⟨w.property, ⟨v, hv, hadj⟩, hall⟩, hadj⟩)
        · intro hu
          have hh : u ∈ S ∧ G.Adj v u := by
            rcases hu with ha | hn
            · exact ⟨((memA _).1 ha).1, (((memA _).1 ha).2 v hv).symm⟩
            · obtain ⟨hu, hadj⟩ := Finset.mem_filter.mp hn
              exact ⟨((memU _).1 hu).1, hadj.symm⟩
          exact ⟨⟨u, hh.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2⟩, rfl⟩
      have hd : Disjoint A (near v) := by
        refine Finset.disjoint_left.mpr fun u ha hn ↦ ?_
        obtain ⟨w, hw, hnw⟩ := ((memU u).mp (Finset.mem_filter.mp hn).1).2.2
        exact hnw (((memA u).mp ha).2 w hw)
      have hN : ∑ u ∈ N, MeasureTheory.volume.real (φ.colors u) =
          (∑ u ∈ A, (f.val u : ℝ)) + ∑ u ∈ near v, (f.val u : ℝ) := by
        rw [← Finset.sum_union hd, ← partition, Finset.sum_map]
        exact Finset.sum_congr rfl fun u _ ↦ hopt.exact_mass u
      have hb := (AvailablePaletteMeasure φ v).2
      change 1 - (∑ u ∈ N, MeasureTheory.volume.real (φ.colors u)) ≤ _ at hb
      rw [hN] at hb
      let T := (far v).subtype (· ∈ S)
      have hm := LostMassListBound h ht hK ψ φ hopt hv
      have hT : ∑ u ∈ T, (MeasureTheory.volume.real (ψ.colors u) - (f.val u.val : ℝ)) =
          ∑ u ∈ far v, ((over u : ℝ) - (f.val u : ℝ)) := by
        refine (Finset.sum_congr rfl (g := fun u : S ↦ (over u.val : ℝ) - (f.val u.val : ℝ))
          (fun u _ ↦ ?_)).trans ?_
        · rw [over_val, hψ]
        · exact Finset.sum_subtype_of_mem (s := far v) (p := (· ∈ S))
            (fun u ↦ (over u : ℝ) - (f.val u : ℝ))
            (fun u hu ↦ ((memU u).mp (Finset.mem_filter.mp hu).1).1)
      change MeasureTheory.volume.real (AvailablePalette φ v) + (∑ u ∈ T, _) ≤ _ at hm
      rw [hT] at hm
      have hraw : 1 - ((∑ u ∈ A, f.val u) + ∑ u ∈ near v, f.val u) +
          (∑ u ∈ far v, (over u - f.val u)) < k / a := by
        apply (Rat.cast_lt (K := ℝ)).mp
        dsimp only [k, a]
        push_cast
        linarith only [hb, hm, hdef]
      have hpart : (∑ u ∈ near v, f.val u) + (∑ u ∈ far v, f.val u) = ∑ u ∈ U, f.val u :=
        Finset.sum_filter_add_sum_filter_not U _ _
      rw [Finset.sum_sub_distrib] at hraw
      rw [hq]
      linarith only [hraw, hA, hpart]

  -- Each lost-demand term is counted once for each nonneighbor in K.
  have hdouble : (∑ v ∈ K, ∑ u ∈ far v, over u) =
      ∑ u ∈ U, (k - x u) * over u := by
    simp_rw [far, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hh : x u + ((K.filter (fun v ↦ ¬ G.Adj u v)).card : ℚ) = k := by
      dsimp only [x, k]
      exact_mod_cast K.card_filter_add_card_filter_not (G.Adj u)
    congr 1
    linarith only [hh]
  have havg : q < ∑ u ∈ U, (f.val u - (k - x u) * over u / k) := by
    have hh := Finset.sum_lt_sum_of_nonempty hK.nonempty row
    rw [Finset.sum_const, nsmul_eq_mul] at hh
    rw [Finset.sum_sub_distrib, hdouble] at hh
    simp only [Finset.sum_const, nsmul_eq_mul] at hh
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← mul_lt_mul_iff_left₀ hk,
      sub_mul (∑ u ∈ U, f.val u), div_mul_cancel₀ _ hk.ne']
    change k * q < k * _ - _ at hh
    simpa only [mul_comm] using hh

  apply havg.trans_le
  apply Finset.sum_le_sum
  intro u hu
  let w : S := ⟨u, ((memU u).mp hu).1⟩
  -- The induced graph discards precisely the neighbors in K.
  have hddeg : H.degree w + (K.filter (G.Adj u)).card = G.degree u := by
    let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
    have hmap : (H.neighborFinset w).map e = (G.neighborFinset u).filter (· ∉ K) := by
      ext z
      rw [Finset.mem_map, Finset.mem_filter, G.mem_neighborFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(H.mem_neighborFinset w y).mp hy, y.property⟩
      · rintro ⟨hadj, hout⟩
        exact ⟨⟨z, hout⟩, (H.mem_neighborFinset w _).mpr hadj, rfl⟩
    have hin : K.filter (G.Adj u) = (G.neighborFinset u).filter (· ∈ K) := by
      ext z
      simp only [Finset.mem_filter, G.mem_neighborFinset, and_comm]
    rw [← H.card_neighborFinset_eq_degree, ← Finset.card_map (f := e), hmap, hin, add_comm,
      Finset.card_filter_add_card_filter_not, G.card_neighborFinset_eq_degree]
  have heq : (H.degree w : ℚ) + x u = d u := by
    dsimp only [x, d]; exact_mod_cast hddeg
  have hdH : (H.degree w : ℚ) + 1 = d u + 1 - x u := by linarith only [heq]
  have hpos : 0 < d u + 1 - x u := hdH ▸ (by positivity : 0 < (H.degree w : ℚ) + 1)
  have hfactor : 0 ≤ k - x u := sub_nonneg.mpr
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
  have hlow : 1 / (d u + 1 - x u) ≤ over u := by
    rw [← hdH, ← show w.val = u from rfl, over_val]
    exact (hdom w).2
  have hdpos : 0 < d u + 1 / 2 := by dsimp only [d]; positivity
  rw [ht]
  change 1 / (d u + 1 / 2) - _ ≤ _
  calc
    _ ≤ 1 / (d u + 1 / 2) - (k - x u) * (1 / (d u + 1 - x u)) / k :=
      sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hfactor) hk.le) _
    _ = _ := by
      let b := d u + 1 / 2
      let c := d u + 1 - x u
      change 1 / b - (k - x u) * (1 / c) / k = (x u * (b - k) + k / 2) / (k * b * c)
      have hb : b ≠ 0 := hdpos.ne'
      have hc : c ≠ 0 := hpos.ne'
      field_simp [hk.ne', hb, hc]
      dsimp only [b, c]
      ring
