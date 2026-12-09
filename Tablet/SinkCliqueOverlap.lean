import Tablet.SinkCliqueArithmetic
import Tablet.NoSimplicialVertex
import Tablet.MeasurableHall
import Tablet.ReservedIndependentExtension
import Tablet.SinkCliqueListEstimate

open MeasureTheory
open scoped Classical

-- [TABLET NODE: SinkCliqueOverlap]
theorem SinkCliqueOverlap {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    (K : Finset V) (hK : G.IsClique (K : Set V)) (d : ℕ)
    (hd : ∀ v ∈ K, G.degree v = d)
    (hnb : ∀ v ∈ K, ∀ w, G.Adj v w → w ∉ K → d ≤ G.degree w)
    (u w : V) (hne : u ≠ w) (hnad : ¬ G.Adj u w)
    (hu : ∀ v ∈ K, G.Adj u v) (hw : ∀ v ∈ K, G.Adj w v)
    (φ : FractionalColoring (G.induce (↑(insert u (insert w K)) : Set V)ᶜ))
    (hφ : ∀ v, volume.real (φ.colors v) = (f.val v.val : ℝ))
    (hLu : (f.val u : ℝ) ≤ volume.real (AvailablePalette φ u))
    (hLw : (f.val w : ℝ) ≤ volume.real (AvailablePalette φ w)) :
    volume.real (AvailablePalette φ u ∩ AvailablePalette φ w) <
      (1 / 2 : ℝ) / max ((G.degree u : ℝ) + G.degree w - d - 1 / 2) ((G.minDegree : ℝ) + 1 / 2) := by
-- BODY
  classical
  have huK : u ∉ K := fun e ↦ (hu u e).ne rfl
  have hwK : w ∉ K := fun e ↦ (hw w e).ne rfl
  have hf (v : V) : (f.val v : ℝ) = 1 / ((G.degree v : ℝ) + 1 / 2) := by
    rw [ht]
    push_cast
    rfl
  have hmin := (NoSimplicialVertex h).2.1
  have degrees (v : V) (hv : v ∈ K) :
      G.minDegree ≤ d ∧ d ≤ G.degree u ∧ d ≤ G.degree w :=
    ⟨(G.minDegree_le_degree v).trans_eq (hd v hv), hnb v hv u (hu v hv).symm huK,
      hnb v hv w (hw v hv).symm hwK⟩
  let M := max ((G.degree u : ℝ) + G.degree w - d - 1 / 2) ((G.minDegree : ℝ) + 1 / 2)
  let c := (1 / 2 : ℝ) / M
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < (G.minDegree : ℝ) + 1 / 2)
    (le_max_right _ _)
  apply lt_of_not_ge
  intro hlarge
  change c ≤ _ at hlarge
  -- An empty clique needs no overlap saving: fill the endpoints using the empty seed.
  have common : ∃ C : Set ℝ, NullMeasurableSet C volume ∧
      C ⊆ AvailablePalette φ u ∩ AvailablePalette φ w ∧
      volume.real C ≤ (f.val u : ℝ) ∧ volume.real C ≤ (f.val w : ℝ) ∧
      (K.Nonempty → volume.real C = c) := by
    as_aux_lemma =>
      by_cases hk : K.Nonempty
      · obtain ⟨v, hv⟩ := hk
        obtain ⟨hδ, hp, hq⟩ := degrees v hv
        have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hmin.trans hδ
        have hp' : (d : ℝ) ≤ G.degree u := by exact_mod_cast hp
        have hq' : (d : ℝ) ≤ G.degree w := by exact_mod_cast hq
        have hm : (G.degree u : ℝ) + G.degree w - d - 1 / 2 ≤ M := le_max_left _ _
        have fit (x : V) (hx : (G.degree x : ℝ) + 1 / 2 ≤ 2 * M) : c ≤ (f.val x : ℝ) := by
          rw [hf]
          apply (div_le_div_iff₀ hM (by positivity)).2
          linarith only [hx]
        have ht₀ : 0 ≤ c := div_nonneg (by norm_num) hM.le
        obtain ⟨_, _, C, _, hsub, hmeas, hmass⟩ :=
          ExactPaletteSubset (((AvailablePaletteMeasure φ u).1).inter (AvailablePaletteMeasure φ w).1)
            (Set.inter_subset_left.trans Set.sdiff_subset) ht₀ hlarge
        exact ⟨C, hmeas, hsub, hmass.le.trans (fit u (by linarith only [hm, hp', hq', h2])),
          hmass.le.trans (fit w (by linarith only [hm, hp', hq', h2])), fun _ ↦ hmass⟩
      · refine ⟨∅, MeasurableSet.empty.nullMeasurableSet, Set.empty_subset _, ?_, ?_,
          fun hk' ↦ (hk hk').elim⟩ <;> simp only [measureReal_empty] <;>
          exact_mod_cast (f.property _).1
  obtain ⟨C, hmC, hsub, hcu, hcw, hmass⟩ := common
  let S := (↑(insert u (insert w K)) : Set V)ᶜ
  let A : Set V := {u, w}
  have apart : Disjoint A S := Set.disjoint_left.mpr (by
    rintro a (rfl | rfl) <;> simp [S])
  have indep : G.IsIndepSet A :=
    (G.isIndepSet_iff).mpr (Set.pairwise_pair.mpr fun _ ↦ ⟨hnad, fun e ↦ hnad e.symm⟩)
  obtain ⟨θ₀, exact₀, _, reserve⟩ := ReservedIndependentExtension φ hφ A apart indep hmC (by
    rintro a (rfl | rfl)
    · exact ⟨hsub.trans Set.inter_subset_left, hcu, hLu⟩
    · exact ⟨hsub.trans Set.inter_subset_right, hcw, hLw⟩)
  let incl (a : ((K : Set V)ᶜ : Set V)) : (A ∪ S : Set V) := ⟨a.val, by
    by_cases ha : a.val ∈ A
    · exact Or.inl ha
    · have ne : a.val ≠ u ∧ a.val ≠ w := by simpa [A] using ha
      exact Or.inr (fun h ↦ a.property ((Finset.mem_insert.mp
        ((Finset.mem_insert.mp h).resolve_left ne.1)).resolve_left ne.2))⟩
  let θ : FractionalColoring (G.induce (K : Set V)ᶜ) :=
    { colors := fun a ↦ θ₀.colors (incl a)
      in_unit := fun a ↦ θ₀.in_unit (incl a)
      measurable := fun a ↦ θ₀.measurable (incl a)
      adj_disjoint := fun {a b} ab ↦ θ₀.adj_disjoint (u := incl a) (v := incl b) ab }
  have hθ (a) : volume.real (θ.colors a) = (f.val a.val : ℝ) := exact₀ (incl a)
  have hC : C ⊆ θ.colors ⟨u, huK⟩ ∩ θ.colors ⟨w, hwK⟩ :=
    Set.subset_inter (reserve ⟨u, Or.inl rfl⟩) (reserve ⟨w, Or.inr rfl⟩)
  have hD : 0 < (d : ℝ) + 1 / 2 := by positivity
  have hlist (v : V) (hv : v ∈ K) :
      (K.card : ℝ) / ((d : ℝ) + 1 / 2) ≤ volume.real (AvailablePalette θ v) := by
    as_aux_lemma =>
      obtain ⟨hδ, hp, hq⟩ := degrees v hv
      have est := SinkCliqueListEstimate K hK v hv d (hd v hv) (hnb v hv)
        u w huK hwK hne (hu v hv).symm (hw v hv).symm θ (fun x ↦ (hθ x).trans (hf x.val))
        C hmC hC
      rw [hmass ⟨v, hv⟩, add_div] at est
      have ar : 0 ≤ (3 / 2 : ℝ) / ((d : ℝ) + 1 / 2) - 1 / ((G.degree u : ℝ) + 1 / 2) -
          1 / ((G.degree w : ℝ) + 1 / 2) + c := by
        dsimp only [c, M]
        have hr := (Rat.cast_nonneg (K := ℝ)).2
          (SinkCliqueArithmetic G.minDegree d (G.degree u) (G.degree w) hmin hδ hp hq)
        push_cast [Rat.cast_max] at hr
        exact hr
      linarith only [ar, est]
  let L (v : K) := AvailablePalette θ v.val
  have unit (v : K) : L v ⊆ Set.Icc 0 1 := Set.sdiff_subset
  have hall (S : Finset K) : (S.card : ℝ) / ((d : ℝ) + 1 / 2) ≤
      volume.real (⋃ v ∈ S, L v) := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    have hcard : S.card ≤ K.card := by simpa only [Fintype.card_coe] using Finset.card_le_univ S
    have hfin : volume (⋃ x ∈ S, L x) ≠ ⊤ := measure_ne_top_of_subset
      (Set.iUnion_subset fun x ↦ Set.iUnion_subset fun _ ↦ unit x)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hD.le).trans
      ((hlist v.val v.property).trans (measureReal_mono
        (Set.subset_iUnion₂_of_subset v hv (by rfl) : L v ⊆ _) hfin))
  obtain ⟨P, hdis, hP⟩ := MeasurableHall L (fun v ↦ (AvailablePaletteMeasure θ v.val).1) unit
    (fun _ ↦ 1 / ((d : ℝ) + 1 / 2)) (fun _ ↦ (one_div_pos.mpr hD).le)
    (fun S ↦ by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one_div] using hall S)
  let D := (K : Set V)ᶜ
  let idx (v : (Dᶜ : Set V)) : K := ⟨v.val, not_not.mp v.property⟩
  let ψ : FractionalColoring (G.induce Dᶜ) :=
    { colors := fun v ↦ P (idx v)
      in_unit := fun v ↦ (hP _).1.trans (unit (idx v))
      measurable := fun v ↦ (hP (idx v)).2.1
      adj_disjoint := fun {a b} hab ↦ hdis (fun he : idx a = idx b ↦
        hab.ne (Subtype.ext (congrArg (fun x : K ↦ x.val) he))) }
  obtain ⟨χ, hOld, hNew⟩ := GlueFractionalColoring θ ψ (fun v ↦ (hP (idx v)).1)
  apply h.uncolorable
  refine ⟨χ, fun v ↦ ?_⟩
  by_cases hv : v ∈ D
  · rw [hOld ⟨v, hv⟩, hθ]
  · rw [hNew ⟨v, hv⟩]
    change (f.val v : ℝ) ≤ volume.real (P (idx ⟨v, hv⟩))
    rw [(hP _).2.2, hf, hd v (not_not.mp hv)]
