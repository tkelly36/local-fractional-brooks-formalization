import Tablet.LostPaletteSpecial

open MeasureTheory
open scoped Classical

-- [TABLET NODE: LostPalettesDisjoint]
theorem LostPalettesDisjoint {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K)
    (ψ φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hopt : OptimizedReduction ⟨fun u ↦ f.val u.val, fun u ↦ f.property u.val⟩ ψ φ)
    (u w : ((K : Set V)ᶜ : Set V)) (huw : u ≠ w)
    (hu : ∃ v ∈ K, G.Adj u.val v) (hw : ∃ v ∈ K, G.Adj w.val v) :
    volume.real ((ψ.colors u \ φ.colors u) ∩ (ψ.colors w \ φ.colors w)) = 0 := by
-- BODY
  classical
  let S := (K : Set V)ᶜ
  let lost (i : S) := ψ.colors i \ φ.colors i
  let A := lost u ∩ lost w
  let B (v : V) := A ∩ AvailablePalette φ v
  let U (c : FractionalColoring (G.induce S)) :=
    ⋃ z ∈ (K : Set V), AvailablePalette c z
  have hfin {T : Set ℝ} (hT : T ⊆ Set.Icc 0 1) : volume T ≠ ⊤ :=
    measure_ne_top_of_subset hT (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hAunit : A ⊆ Set.Icc 0 1 := fun _ hx ↦ ψ.in_unit u hx.1.1
  change volume.real A = 0
  by_contra hn

  -- Outside the two null exceptions, any witnessing list at u must also see w.
  let J := {v : V // v ∈ K ∧ G.Adj v u.val ∧ G.Adj v w.val}
  have hex : ∃ v : J, 0 < volume.real (B v.val) := by
    by_contra! hnone
    have hnull (i : S) (hi : ∃ v ∈ K, G.Adj i.val v) :
        volume (lost i \ SpecialPalette φ i.val) = 0 :=
      (measureReal_eq_zero_iff (hfin (fun _ hx ↦ ψ.in_unit i hx.1.1))).mp
        (LostPaletteSpecial h ht hK ψ φ hopt i hi)
    have hcover : A ⊆ ((lost u \ SpecialPalette φ u.val) ∪
        (lost w \ SpecialPalette φ w.val)) ∪ ⋃ v : J, B v.val := by
      intro x hx
      by_cases hsu : x ∈ SpecialPalette φ u.val
      · by_cases hsw : x ∈ SpecialPalette φ w.val
        · obtain ⟨v, hv, hl⟩ := Set.mem_iUnion₂.mp hsu.1
          have hvw : G.Adj w.val v := by
            by_contra hno
            exact hsw.2 (Set.mem_iUnion₂.mpr ⟨v, ⟨hv.1, hno⟩, hl⟩)
          exact Or.inr (Set.mem_iUnion.mpr
            ⟨⟨v, hv.1, (show G.Adj u.val v from hv.2).symm, hvw.symm⟩, hx, hl⟩)
        · exact Or.inl (Or.inr ⟨hx.2, hsw⟩)
      · exact Or.inl (Or.inl ⟨hx.1, hsu⟩)
    have hBnull (v : J) : volume (B v.val) = 0 :=
      (measureReal_eq_zero_iff (hfin (Set.inter_subset_left.trans hAunit))).mp
        (le_antisymm (hnone v) measureReal_nonneg)
    exact hn ((measureReal_eq_zero_iff (hfin hAunit)).mpr (measure_mono_null hcover
      (measure_union_null (measure_union_null (hnull u hu) (hnull w hw))
        (measure_iUnion_null hBnull))))
  obtain ⟨⟨v, hv, hvu, hvw⟩, hBpos⟩ := hex
  let W (i : S) := SwitchablePalette φ i v
  let m := min (volume.real (B v)) (min (volume.real (W u)) (volume.real (W w)))
  have hm : 0 < m := lt_min hBpos (lt_min
    (SwitchablePalettePositive h ht hK φ hopt.exact_mass u hv hvu)
    (SwitchablePalettePositive h ht hK φ hopt.exact_mass w hv hvw))
  have hBm : NullMeasurableSet (B v) volume :=
    (((ψ.measurable u).diff (φ.measurable u)).inter
      ((ψ.measurable w).diff (φ.measurable w))).inter (AvailablePaletteMeasure φ v).1
  obtain ⟨_, _, C, _, hCB, hCm, hCt⟩ := ExactPaletteSubset hBm
    (Set.inter_subset_left.trans hAunit) hm.le (min_le_left ..)
  have hCU : C ⊆ U φ := fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨v, hv, (hCB hx).2⟩
  have hCunit : C ⊆ Set.Icc 0 1 := fun _ hx ↦ hAunit (hCB hx).1
  let I := {i : S // i = u ∨ i = w}
  let iu : I := ⟨u, Or.inl rfl⟩
  let iw : I := ⟨w, Or.inr rfl⟩
  have hClost (i : I) : C ⊆ lost i.val := by
    rcases i.property with he | he
    · rw [he]; exact fun _ hx ↦ (hCB hx).1.1
    · rw [he]; exact fun _ hx ↦ (hCB hx).1.2
  have hUm : NullMeasurableSet (U φ) volume :=
    NullMeasurableSet.iUnion fun z ↦ NullMeasurableSet.iUnion fun _ ↦
      (AvailablePaletteMeasure φ z).1
  have hcut (i : I) : ∃ D ⊆ W i.val, NullMeasurableSet D volume ∧ volume.real D = m := by
    have hWm : NullMeasurableSet (W i.val) volume :=
      (φ.measurable i.val).diff (hUm.union (NullMeasurableSet.iUnion fun z ↦
        NullMeasurableSet.iUnion fun _ ↦ φ.measurable z))
    have hle : m ≤ volume.real (W i.val) := by
      rcases i.property with he | he
      · rw [he]; exact (min_le_right ..).trans (min_le_left ..)
      · rw [he]; exact (min_le_right ..).trans (min_le_right ..)
    obtain ⟨_, _, D, _, hd, hdm, hdt⟩ := ExactPaletteSubset hWm
      (fun _ hx ↦ φ.in_unit i.val hx.1) hm.le hle
    exact ⟨D, hd, hdm, hdt⟩
  choose D hDW hDm hDt using hcut
  have hDφ (i : I) : D i ⊆ φ.colors i.val := fun _ hx ↦ (hDW i hx).1
  have hDunit (i : I) := (hDφ i).trans (φ.in_unit i.val)
  have hsep (i : I) : Disjoint (U φ) (D i) :=
    Set.disjoint_left.mpr fun _ hx hd ↦ (hDW i hd).2 (Or.inl hx)

  -- Remove each private piece and add the same C at both vertices.
  let P (z : S) := if hz : z = u ∨ z = w then (φ.colors z \ D ⟨z, hz⟩) ∪ C else φ.colors z
  have hPi (i : I) : P i.val = (φ.colors i.val \ D i) ∪ C := dif_pos i.property
  have hPo {z : S} (hz : ¬ (z = u ∨ z = w)) : P z = φ.colors z := dif_neg hz
  have hsub (z : S) : P z ⊆ ψ.colors z := by
    by_cases hz : z = u ∨ z = w
    · rw [hPi ⟨z, hz⟩]
      exact Set.union_subset (Set.sdiff_subset.trans (hopt.subcolors z))
        ((hClost ⟨z, hz⟩).trans Set.sdiff_subset)
    · rw [hPo hz]; exact hopt.subcolors z
  let θ : FractionalColoring (G.induce S) :=
    { colors := P
      in_unit := fun z ↦ (hsub z).trans (ψ.in_unit z)
      measurable := fun z ↦ by
        by_cases hz : z = u ∨ z = w
        · rw [hPi ⟨z, hz⟩]
          exact ((φ.measurable z).diff (hDm _)).union hCm
        · rw [hPo hz]; exact φ.measurable z
      adj_disjoint := fun {y z} he ↦ (ψ.adj_disjoint he).mono (hsub y) (hsub z) }
  have hmass (z : S) : volume.real (P z) = (f.val z.val : ℝ) := by
    by_cases hz : z = u ∨ z = w
    · let i : I := ⟨z, hz⟩
      have hdis : Disjoint (φ.colors z \ D i) C :=
        Set.disjoint_left.mpr fun _ hx hc ↦ (hClost i hc).2 hx.1
      have hsplit := measureReal_inter_add_sdiff₀ (hDm i) (hfin (φ.in_unit z))
      rw [Set.inter_eq_right.mpr (hDφ i)] at hsplit
      rw [hPi i, measureReal_union₀ hCm hdis.aedisjoint
        (hfin (Set.sdiff_subset.trans (φ.in_unit z))) (hfin hCunit), hCt, ← hDt i,
        add_comm, hsplit]
      exact hopt.exact_mass z
    · rw [hPo hz]; exact hopt.exact_mass z

  -- Away from C no palette grew. At its owner each private piece disappeared.
  have hretain {z : S} {x : ℝ} (hp : x ∈ P z) (hc : x ∉ C) : x ∈ φ.colors z := by
    by_cases hz : z = u ∨ z = w
    · rw [hPi ⟨z, hz⟩] at hp
      exact (hp.resolve_right hc).1
    · rwa [hPo hz] at hp
  have hkeep : U φ \ C ⊆ U θ := by
    rintro x ⟨hx, hc⟩
    obtain ⟨z, hz, hl⟩ := Set.mem_iUnion₂.mp hx
    apply Set.mem_iUnion₂.mpr
    refine ⟨z, hz, hl.1, ?_⟩
    intro hs
    obtain ⟨y, hzy, hp⟩ := Set.mem_iUnion₂.mp hs
    exact hl.2 (Set.mem_iUnion₂.mpr ⟨y, hzy, hretain hp hc⟩)
  have hnew (i : I) : D i ⊆ U θ := by
    intro x hx
    have hc : x ∉ C := fun ha ↦ Set.disjoint_left.mp (hsep i) (hCU ha) hx
    apply Set.mem_iUnion₂.mpr
    refine ⟨v, hv, hDunit i hx, ?_⟩
    intro hs
    obtain ⟨z, hvz, hp⟩ := Set.mem_iUnion₂.mp hs
    change x ∈ P z at hp
    by_cases he : z = i.val
    · rw [he, hPi] at hp
      exact (hp.resolve_right hc).2 hx
    · exact (hDW i hx).2 (Or.inr (Set.mem_iUnion₂.mpr ⟨z, ⟨he, hvz⟩, hretain hp hc⟩))
  have hpair : Disjoint (D iu) (D iw) := Set.disjoint_left.mpr fun _ hu' hw' ↦
    (hDW iu hu').2 (Or.inr (Set.mem_iUnion₂.mpr ⟨w, ⟨huw.symm, hvw⟩, hDφ iw hw'⟩))

  -- The old union loses at most m and gains two disjoint pieces of mass m.
  have hUunit (c : FractionalColoring (G.induce S)) : U c ⊆ Set.Icc 0 1 :=
    Set.iUnion_subset fun z ↦ Set.iUnion_subset fun _ ↦
      (show AvailablePalette c z ⊆ _ from fun _ hx ↦ hx.1)
  have hgain := measureReal_mono (Set.union_subset hkeep
    (Set.union_subset (hnew iu) (hnew iw))) (hfin (hUunit θ))
  have hsepBoth : Disjoint (U φ \ C) (D iu ∪ D iw) :=
    ((hsep iu).union_right (hsep iw)).mono_left Set.sdiff_subset
  rw [measureReal_union₀ ((hDm iu).union (hDm iw)) hsepBoth.aedisjoint
      (hfin (Set.sdiff_subset.trans (hUunit φ))) (hfin (Set.union_subset (hDunit iu) (hDunit iw))),
    measureReal_union₀ (hDm iw) hpair.aedisjoint (hfin (hDunit iu)) (hfin (hDunit iw)),
    hDt iu, hDt iw] at hgain
  have hsplit := measureReal_inter_add_sdiff₀ hCm (hfin (hUunit φ))
  rw [Set.inter_eq_right.mpr hCU, hCt] at hsplit
  have hindex (c : FractionalColoring (G.induce S)) :
      (⋃ z : (Sᶜ : Set V), AvailablePalette c z.val) = U c := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hl⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨z.val, by simpa only [S, compl_compl] using z.property, hl⟩
    · intro hx
      obtain ⟨z, hz, hl⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨z, by simpa only [S, compl_compl] using hz⟩, hl⟩
  have hmax : volume.real (U θ) ≤ volume.real (U φ) := by
    rw [← hindex θ, ← hindex φ]
    exact (hopt.optimal θ hsub hmass).1
  linarith only [hgain, hsplit, hmax, hm]
