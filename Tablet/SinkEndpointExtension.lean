import Tablet.AvailablePaletteMeasure
import Tablet.ExactPaletteSubset
import Tablet.GlueFractionalColoring
import Tablet.Demand

open MeasureTheory
open scoped Classical

-- [TABLET NODE: SinkEndpointExtension]
theorem SinkEndpointExtension {V : Type*} [Fintype V] {G : SimpleGraph V} (f : Demand V)
    (K : Finset V) (u w : V) (hu : u ∉ K) (hw : w ∉ K) (hne : u ≠ w) (hn : ¬ G.Adj u w)
    (φ : FractionalColoring (G.induce (↑(insert u (insert w K)) : Set V)ᶜ))
    (hφ : ∀ v, volume.real (φ.colors v) = (f.val v.val : ℝ))
    (hLu : (f.val u : ℝ) ≤ volume.real (AvailablePalette φ u))
    (hLw : (f.val w : ℝ) ≤ volume.real (AvailablePalette φ w))
    (C : Set ℝ) (hm : NullMeasurableSet C volume)
    (hC : C ⊆ AvailablePalette φ u ∩ AvailablePalette φ w)
    (hcu : volume.real C ≤ (f.val u : ℝ)) (hcw : volume.real C ≤ (f.val w : ℝ)) :
    ∃ θ : FractionalColoring (G.induce (K : Set V)ᶜ),
      (∀ v, volume.real (θ.colors v) = (f.val v.val : ℝ)) ∧
      (∀ v, ∀ hv : v.val ∉ K, θ.colors ⟨v.val, hv⟩ = φ.colors v) ∧
      C ⊆ θ.colors ⟨u, hu⟩ ∩ θ.colors ⟨w, hw⟩ := by
-- BODY
  classical
  have finiteMass {A : Set ℝ} (ha : A ⊆ Set.Icc 0 1) : volume A ≠ ⊤ :=
    measure_ne_top_of_subset ha (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have pick (x : V) (hsub : C ⊆ AvailablePalette φ x)
      (hc : volume.real C ≤ (f.val x : ℝ)) (hl : (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x)) :
      ∃ A : Set ℝ, C ⊆ A ∧ A ⊆ AvailablePalette φ x ∧ NullMeasurableSet A volume ∧
        volume.real A = (f.val x : ℝ) := by
    as_aux_lemma =>
      let L := AvailablePalette φ x
      have hunit : L ⊆ Set.Icc 0 1 := Set.sdiff_subset
      have hL : NullMeasurableSet L volume := (AvailablePaletteMeasure φ x).1
      have hs := measureReal_inter_add_sdiff₀ (s := L) hm (finiteMass hunit)
      rw [Set.inter_eq_right.mpr hsub] at hs
      obtain ⟨_, _, B, _, hB, hmB, hmass⟩ := ExactPaletteSubset (hL.diff hm)
        (Set.sdiff_subset.trans hunit) (sub_nonneg.mpr hc)
        (show (f.val x : ℝ) - volume.real C ≤ volume.real (L \ C) by linarith only [hs, hl])
      have hdis : Disjoint C B := Set.disjoint_left.mpr fun _ hz hz' ↦ (hB hz').2 hz
      refine ⟨C ∪ B, Set.subset_union_left, Set.union_subset hsub (hB.trans Set.sdiff_subset),
        hm.union hmB, ?_⟩
      rw [measureReal_union₀ hmB hdis.aedisjoint (finiteMass (hsub.trans hunit))
        (finiteMass (hB.trans (Set.sdiff_subset.trans hunit))), hmass]
      ring
  obtain ⟨A, hCA, hAu, hmA, heA⟩ := pick u (hC.trans Set.inter_subset_left) hcu hLu
  obtain ⟨B, hCB, hBw, hmB, heB⟩ := pick w (hC.trans Set.inter_subset_right) hcw hLw
  let S := (↑(insert u (insert w K)) : Set V)ᶜ
  let D := (K : Set V)ᶜ
  let T : Set D := {x | x.val ∈ S}
  have old_out (v : S) : v.val ∉ K := by
    intro h
    exact v.property (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  let old (v : T) : S := ⟨v.val.val, v.property⟩
  let back (v : S) : T := ⟨⟨v.val, old_out v⟩, v.property⟩
  let φ₀ : FractionalColoring ((G.induce D).induce T) :=
    { colors := fun v ↦ φ.colors (old v)
      in_unit := fun v ↦ φ.in_unit (old v)
      measurable := fun v ↦ φ.measurable (old v)
      adj_disjoint := fun {a b} hab ↦ φ.adj_disjoint (u := old a) (v := old b) hab }
  have same (x : D) : AvailablePalette φ₀ x = AvailablePalette φ x.val := by
    unfold AvailablePalette
    congr 1
    apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro v
      exact Set.subset_iUnion_of_subset (old v) fun _ hx ↦ hx
    · apply Set.iUnion_subset
      intro v
      exact Set.subset_iUnion_of_subset (back v) fun _ hx ↦ hx
  have cases' (v : (Tᶜ : Set D)) : v.val.val = u ∨ v.val.val = w := by
    have hv : v.val.val ∉ S := v.property
    have hout : v.val.val ∉ K := v.val.property
    by_contra! h
    exact hv (by simpa [S, h.1, h.2] using hout)
  let Q (v : (Tᶜ : Set D)) := if v.val.val = u then A else B
  have hlist (v : (Tᶜ : Set D)) : Q v ⊆ AvailablePalette φ v.val.val := by
    rcases cases' v with e | e
    · simpa [Q, e] using hAu
    · simpa [Q, e, hne.symm] using hBw
  let ψ : FractionalColoring ((G.induce D).induce Tᶜ) :=
    { colors := Q
      in_unit := fun v ↦ (hlist v).trans Set.sdiff_subset
      measurable := fun v ↦ by dsimp only [Q]; split <;> assumption
      adj_disjoint := by
        intro a b hab
        have he : G.Adj a.val.val b.val.val := hab
        rcases cases' a with ha | ha <;> rcases cases' b with hb | hb <;> rw [ha, hb] at he
        · exact (he.ne rfl).elim
        · exact (hn he).elim
        · exact (hn he.symm).elim
        · exact (he.ne rfl).elim }
  obtain ⟨θ, hold, hnew⟩ := GlueFractionalColoring φ₀ ψ (fun v ↦ same v.val ▸ hlist v)
  have eu : (⟨u, hu⟩ : D) ∉ T := by simp [T, S]
  have ew : (⟨w, hw⟩ : D) ∉ T := by simp [T, S]
  refine ⟨θ, ?_, fun v _ ↦ hold (back v), ?_⟩
  · intro v
    by_cases hv : v ∈ T
    · rw [hold ⟨v, hv⟩]
      exact hφ (old ⟨v, hv⟩)
    · rw [hnew ⟨v, hv⟩]
      change volume.real (if v.val = u then A else B) = (f.val v.val : ℝ)
      rcases cases' ⟨v, hv⟩ with e | e
      · change v.val = u at e
        simpa [e] using heA
      · change v.val = w at e
        simpa [e, hne.symm] using heB
  · rw [hnew ⟨⟨u, hu⟩, eu⟩, hnew ⟨⟨w, hw⟩, ew⟩]
    simpa [ψ, Q, hne.symm] using Set.subset_inter hCA hCB
