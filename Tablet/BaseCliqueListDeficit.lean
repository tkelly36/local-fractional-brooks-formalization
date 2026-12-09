import Tablet.BaseCliqueOutsideNeighborMass
import Tablet.MeasurableHall

open MeasureTheory
open scoped Classical

-- [TABLET NODE: BaseCliqueListDeficit]
theorem BaseCliqueListDeficit {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) (φ : FractionalColoring (G.induce (K : Set V)ᶜ))
    (hφ : ∀ u, volume.real (φ.colors u) = (f.val u.val : ℝ)) :
    (∀ v ∈ K, ((K.card : ℝ) + 1 / 2) / ((G.minDegree : ℝ) + 3 / 2) ≤
      volume.real (AvailablePalette φ v)) ∧
    volume.real (⋃ v ∈ (K : Set V), AvailablePalette φ v) <
      (K.card : ℝ) / ((G.minDegree : ℝ) + 1 / 2) := by
-- BODY
  classical
  let S : Set V := (K : Set V)ᶜ
  let N (v : V) := Finset.univ.filter (fun u : S ↦ G.Adj v u.val)
  have hout (v : V) (hv : v ∈ K) := BaseCliqueOutsideNeighborMass h ht hK φ hφ hv
  have hf (v : V) : (f.val v : ℝ) = 1 / ((G.degree v : ℝ) + 1 / 2) := by
    rw [ht]
    push_cast
    rfl
  have hden : 0 < (G.minDegree : ℝ) + 3 / 2 := by positivity
  have hbase : 0 < (G.minDegree : ℝ) + 1 / 2 := by positivity
  have hlist (v : V) (hv : v ∈ K) :
      ((K.card : ℝ) + 1 / 2) / ((G.minDegree : ℝ) + 3 / 2) ≤
        volume.real (AvailablePalette φ v) := by
    obtain ⟨hcount, hsum⟩ := hout v hv
    have hc : ((N v).card : ℝ) + K.card = (G.minDegree : ℝ) + 1 := by exact_mod_cast hcount
    calc
      _ = 1 - (N v).card / ((G.minDegree : ℝ) + 3 / 2) := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hden.ne']
        linarith only [hc]
      _ ≤ 1 - (N v).sum (fun u ↦ volume.real (φ.colors u)) := sub_le_sub_left hsum _
      _ ≤ _ := (AvailablePaletteMeasure φ v).2
  refine ⟨hlist, ?_⟩
  by_contra! hfull
  apply h.uncolorable
  let L (v : K) := AvailablePalette φ v.val
  have hunit (v : K) : L v ⊆ Set.Icc 0 1 := fun _ hx ↦ hx.1
  have hall (T : Finset K) : (T.card : ℝ) / ((G.minDegree : ℝ) + 1 / 2) ≤
      volume.real (⋃ v ∈ T, L v) := by
    by_cases ht0 : T = ∅
    · simp [ht0]
    by_cases htall : T = Finset.univ
    · have hU : (⋃ v ∈ T, L v) = ⋃ v ∈ (K : Set V), AvailablePalette φ v := by
        ext x
        simp only [htall, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Subtype.exists,
          Finset.mem_coe, L]
      rw [hU, htall, Finset.card_univ, Fintype.card_coe]
      exact hfull
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr ht0
    have htcard : T.card + 1 ≤ K.card := by
      simpa only [Fintype.card_coe] using Nat.succ_le_of_lt (T.card_lt_iff_ne_univ.mpr htall)
    have hsmall : (T.card : ℝ) + 1 ≤ K.card := by exact_mod_cast htcard
    have hkNat : K.card ≤ G.minDegree + 1 := (Nat.le_add_left ..).trans_eq (hout v v.property).1
    have hk : (K.card : ℝ) ≤ (G.minDegree : ℝ) + 1 := by exact_mod_cast hkNat
    have hfin : volume (⋃ w ∈ T, L w) ≠ ⊤ := measure_ne_top_of_subset
      (Set.iUnion_subset fun w ↦ Set.iUnion_subset fun _ ↦ hunit w)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    calc
      _ ≤ ((K.card : ℝ) - 1 / 2) / ((G.minDegree : ℝ) + 1 / 2) :=
        div_le_div_of_nonneg_right (by linarith only [hsmall]) hbase.le
      _ ≤ ((K.card : ℝ) + 1 / 2) / ((G.minDegree : ℝ) + 3 / 2) := by
        apply (div_le_div_iff₀ hbase hden).mpr
        nlinarith only [hk]
      _ ≤ volume.real (L v) := hlist v v.property
      _ ≤ _ := measureReal_mono (Set.subset_iUnion₂_of_subset v hv (by rfl)) hfin
  obtain ⟨P, hdis, hP⟩ := MeasurableHall L (fun v ↦ (AvailablePaletteMeasure φ v.val).1) hunit
    (fun _ ↦ 1 / ((G.minDegree : ℝ) + 1 / 2)) (fun _ ↦ (one_div_pos.mpr hbase).le)
    (fun T ↦ by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one_div] using hall T)
  let idx (v : (Sᶜ : Set V)) : K := ⟨v.val, not_not.mp v.property⟩
  let ψ : FractionalColoring (G.induce Sᶜ) :=
    { colors := fun v ↦ P (idx v)
      in_unit := fun v ↦ (hP _).1.trans (hunit (idx v))
      measurable := fun v ↦ (hP (idx v)).2.1
      adj_disjoint := fun {u v} huv ↦ hdis (fun he : idx u = idx v ↦
        huv.ne (Subtype.ext (congrArg (fun w : K ↦ w.val) he))) }
  obtain ⟨θ, hS, hc⟩ := GlueFractionalColoring φ ψ (fun v ↦ (hP (idx v)).1)
  refine ⟨θ, fun v ↦ ?_⟩
  by_cases hv : v ∈ S
  · rw [hS ⟨v, hv⟩, hφ]
  · rw [hc ⟨v, hv⟩]
    change (f.val v : ℝ) ≤ volume.real (P (idx ⟨v, hv⟩))
    rw [(hP _).2.2, hf, hK.degree_eq v (not_not.mp hv)]
