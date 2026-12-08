import Tablet.SpecialPalette
import Tablet.SwitchablePalettePositive
import Tablet.OptimizedReduction

open MeasureTheory
open scoped Classical

-- [TABLET NODE: LostPaletteSpecial]
theorem LostPaletteSpecial {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K)
    (ψ φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hopt : OptimizedReduction ⟨fun u ↦ f.val u.val, fun u ↦ f.property u.val⟩ ψ φ)
    (u : ((K : Set V)ᶜ : Set V)) (hu : ∃ v ∈ K, G.Adj u.val v) :
    volume.real ((ψ.colors u \ φ.colors u) \ SpecialPalette φ u.val) = 0 := by
-- BODY
  classical
  obtain ⟨v, hv, huv⟩ := hu
  let S := (K : Set V)ᶜ
  let U (c : FractionalColoring (G.induce S)) :=
    ⋃ w ∈ (K : Set V), AvailablePalette c w
  let A := (ψ.colors u \ φ.colors u) \ SpecialPalette φ u.val
  let B := SwitchablePalette φ u v
  change volume.real A = 0
  by_contra hn
  have hApos : 0 < volume.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  have hBpos : 0 < volume.real B :=
    SwitchablePalettePositive h ht hK φ hopt.exact_mass u hv huv.symm
  have hLm (T : Set V) : NullMeasurableSet (⋃ w ∈ T, AvailablePalette φ w) volume :=
    NullMeasurableSet.iUnion fun w ↦ NullMeasurableSet.iUnion fun _ ↦
      (AvailablePaletteMeasure φ w).1
  have hAm : NullMeasurableSet A volume :=
    ((ψ.measurable u).diff (φ.measurable u)).diff ((hLm _).diff (hLm _))
  have hBm : NullMeasurableSet B volume :=
    (φ.measurable u).diff ((hLm _).union (NullMeasurableSet.iUnion fun w ↦
      NullMeasurableSet.iUnion fun _ ↦ φ.measurable w))
  let t := min (volume.real A) (volume.real B)
  have htpos : 0 < t := lt_min hApos hBpos
  obtain ⟨_, _, C, _, hCA, hCm, hCt⟩ := ExactPaletteSubset hAm
    (fun x hx ↦ ψ.in_unit u hx.1.1) htpos.le (min_le_left ..)
  obtain ⟨_, _, D, _, hDB, hDm, hDt⟩ := ExactPaletteSubset hBm
    (fun x hx ↦ φ.in_unit u hx.1) htpos.le (min_le_right ..)
  have hDφ : D ⊆ φ.colors u := fun _ hx ↦ (hDB hx).1
  have hCψ : C ⊆ ψ.colors u := fun _ hx ↦ (hCA hx).1.1
  have hdis : Disjoint (φ.colors u) C :=
    Set.disjoint_left.mpr fun _ hx hC ↦ (hCA hC).1.2 hx
  have hfin {T : Set ℝ} (hT : T ⊆ Set.Icc 0 1) : volume T ≠ ⊤ :=
    measure_ne_top_of_subset hT (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

  -- Exchange the two pieces at u and inherit disjointness from the overcoloring.
  let P (w : S) := if w = u then (φ.colors u \ D) ∪ C else φ.colors w
  have hPu : P u = (φ.colors u \ D) ∪ C := if_pos rfl
  have hPw {w : S} (hw : w ≠ u) : P w = φ.colors w := if_neg hw
  have hsub (w : S) : P w ⊆ ψ.colors w := by
    by_cases hw : w = u
    · subst w
      rw [hPu]
      exact Set.union_subset (Set.sdiff_subset.trans (hopt.subcolors u)) hCψ
    · rw [hPw hw]
      exact hopt.subcolors w
  let θ : FractionalColoring (G.induce S) :=
    { colors := P
      in_unit := fun w ↦ (hsub w).trans (ψ.in_unit w)
      measurable := fun w ↦ by
        by_cases hw : w = u
        · subst w
          rw [hPu]
          exact ((φ.measurable u).diff hDm).union hCm
        · rw [hPw hw]
          exact φ.measurable w
      adj_disjoint := fun {w z} hwz ↦ (ψ.adj_disjoint hwz).mono (hsub w) (hsub z) }
  have hmass (w : S) : volume.real (P w) = (f.val w.val : ℝ) := by
    by_cases hw : w = u
    · subst w
      have hsplit := measureReal_inter_add_sdiff₀ hDm (hfin (φ.in_unit u))
      rw [Set.inter_eq_right.mpr hDφ] at hsplit
      rw [hPu, measureReal_union₀ hCm (hdis.mono_left Set.sdiff_subset).aedisjoint
        (hfin (Set.sdiff_subset.trans (φ.in_unit u))) (hfin (hCψ.trans (ψ.in_unit u))),
        hCt, ← hDt, add_comm, hsplit]
      exact hopt.exact_mass u
    · rw [hPw hw]
      exact hopt.exact_mass w

  -- An old list witness still works unless it sees u and the point was added at u.
  have hkeep {x : ℝ} {w : V} (hx : x ∈ AvailablePalette φ w)
      (hok : x ∉ C ∨ ¬ G.Adj w u.val) : x ∈ AvailablePalette θ w := by
    refine ⟨hx.1, ?_⟩
    intro hz
    obtain ⟨z, hwz, hp⟩ := Set.mem_iUnion₂.mp hz
    change x ∈ P z at hp
    by_cases he : z = u
    · subst z
      rw [hPu] at hp
      rcases hp with hp | hp
      · exact hx.2 (Set.mem_iUnion₂.mpr ⟨u, hwz, hp.1⟩)
      · exact hok.elim (fun hn ↦ hn hp) (fun hn ↦ hn hwz)
    · rw [hPw he] at hp
      exact hx.2 (Set.mem_iUnion₂.mpr ⟨z, hwz, hp⟩)
  have hold : U φ ⊆ U θ := by
    intro x hx
    obtain ⟨w, hw, hlist⟩ := Set.mem_iUnion₂.mp hx
    by_cases hxc : x ∈ C
    · by_cases hadj : G.Adj w u.val
      · have hj : x ∈ ⋃ z ∈ (K : Set V) ∩ G.neighborSet u.val, AvailablePalette φ z :=
          Set.mem_iUnion₂.mpr ⟨w, ⟨hw, hadj.symm⟩, hlist⟩
        have hm : x ∈ ⋃ z ∈ (K : Set V) \ G.neighborSet u.val, AvailablePalette φ z := by
          by_contra hnM
          exact (hCA hxc).2 ⟨hj, hnM⟩
        obtain ⟨z, hz, hl⟩ := Set.mem_iUnion₂.mp hm
        exact Set.mem_iUnion₂.mpr
          ⟨z, hz.1, hkeep hl (Or.inr (fun haz ↦ hz.2 haz.symm))⟩
      · exact Set.mem_iUnion₂.mpr ⟨w, hw, hkeep hlist (Or.inr hadj)⟩
    · exact Set.mem_iUnion₂.mpr ⟨w, hw, hkeep hlist (Or.inl hxc)⟩

  -- The removed piece is newly available at v and was outside every old list.
  have hnew : D ⊆ U θ := by
    intro x hx
    apply Set.mem_iUnion₂.mpr
    refine ⟨v, hv, φ.in_unit u (hDφ hx), ?_⟩
    intro hz
    obtain ⟨z, hvz, hp⟩ := Set.mem_iUnion₂.mp hz
    change x ∈ P z at hp
    by_cases he : z = u
    · subst z
      rw [hPu] at hp
      exact hp.elim (fun hd ↦ hd.2 hx) (fun hc ↦ (hCA hc).1.2 (hDφ hx))
    · rw [hPw he] at hp
      exact (hDB hx).2 (Or.inr (Set.mem_iUnion₂.mpr ⟨z, ⟨he, hvz⟩, hp⟩))
  have hsep : Disjoint (U φ) D :=
    Set.disjoint_left.mpr fun _ hU hd ↦ (hDB hd).2 (Or.inl hU)
  have hUunit (c : FractionalColoring (G.induce S)) : U c ⊆ Set.Icc 0 1 :=
    Set.iUnion_subset fun w ↦ Set.iUnion_subset fun _ ↦
      (show AvailablePalette c w ⊆ _ from fun _ hx ↦ hx.1)
  have hgain := measureReal_mono (Set.union_subset hold hnew) (hfin (hUunit θ))
  rw [measureReal_union₀ hDm hsep.aedisjoint (hfin (hUunit φ))
    (hfin (hDφ.trans (φ.in_unit u))), hDt] at hgain
  have hindex (c : FractionalColoring (G.induce S)) :
      (⋃ w : (Sᶜ : Set V), AvailablePalette c w.val) = U c := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨w.val, by simpa only [S, compl_compl] using w.property, hw⟩
    · intro hx
      obtain ⟨w, hw, hl⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨w, by simpa only [S, compl_compl] using hw⟩, hl⟩
  have hmax : volume.real (U θ) ≤ volume.real (U φ) := by
    rw [← hindex θ, ← hindex φ]
    exact (hopt.optimal θ hsub hmass).1
  exact (not_lt_of_ge hmax) ((lt_add_of_pos_right _ htpos).trans_le hgain)
