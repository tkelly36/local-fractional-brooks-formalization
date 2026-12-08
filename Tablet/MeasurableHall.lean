import Tablet.PaletteCellPartition
import Tablet.ExactPaletteSubset
import Mathlib.Order.Preorder.Finite

open MeasureTheory
open scoped BigOperators

-- [TABLET NODE: MeasurableHall]
theorem MeasurableHall {V : Type*} [Fintype V] (L : V → Set ℝ)
    (hL : ∀ v, NullMeasurableSet (L v) volume) (hunit : ∀ v, L v ⊆ Set.Icc 0 1)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hhall : ∀ S : Finset V, (∑ v ∈ S, g v) ≤ volume.real (⋃ v ∈ S, L v)) :
    ∃ P : V → Set ℝ, Pairwise (fun v w ↦ Disjoint (P v) (P w)) ∧
      ∀ v, P v ⊆ L v ∧ NullMeasurableSet (P v) volume ∧ volume.real (P v) = g v := by
-- BODY
  classical
  obtain ⟨hm, hd, _, hlist⟩ := PaletteCellPartition L hL hunit
  let cell := PaletteCell L
  have hunit' (T : Finset V) : cell T ⊆ Set.Icc 0 1 := fun _ hx ↦ hx.1
  have hfin (T : Finset V) : volume (cell T) ≠ ⊤ :=
    measure_ne_top_of_subset (hunit' T) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let touch (S : Finset V) := Finset.univ.filter (fun T : Finset V ↦ ∃ v ∈ S, v ∈ T)
  have hcuts (S : Finset V) : ∑ v ∈ S, g v ≤ ∑ T ∈ touch S, volume.real (cell T) := by
    have hU : (⋃ v ∈ S, L v) = ⋃ T ∈ touch S, cell T := by
      ext x
      simp only [Set.mem_iUnion, touch, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨v, hv, hx⟩
        rw [← hlist v] at hx
        obtain ⟨T, hT, hx⟩ := Set.mem_iUnion₂.mp hx
        exact ⟨T, ⟨v, hv, hT⟩, hx⟩
      · rintro ⟨T, ⟨v, hv, hT⟩, hx⟩
        exact ⟨v, hv, (hx.2 v).mp hT⟩
    rw [← measureReal_biUnion_finset₀ (μ := volume) (f := cell)
      (fun _ _ _ _ h ↦ (hd h).aedisjoint) (fun T _ ↦ hm T) (fun T _ ↦ hfin T), ← hU]
    exact hhall S
  let rows (v : V) := Finset.univ.filter (fun T : Finset V ↦ v ∈ T)
  have allocation :
      ∃ a : Finset V → V → ℝ, (∀ T, ∀ v ∈ T, 0 ≤ a T v) ∧
        (∀ T, ∑ v ∈ T, a T v ≤ volume.real (cell T)) ∧
        ∀ v, ∑ T ∈ rows v, a T v = g v := by
    let c (T : Finset V) := volume.real (cell T)
    have hc (T : Finset V) : 0 ≤ c T := measureReal_nonneg
    let M := (Finset V × V) → ℝ
    let row (x : M) (T : Finset V) := ∑ v, x (T, v)
    let col (x : M) (v : V) := ∑ T, x (T, v)
    let total (x : M) := ∑ v, col x v
    let cap (p : Finset V × V) := if p.2 ∈ p.1 then c p.1 else 0
    let K : Set M := Set.Icc (fun _ ↦ 0) cap ∩
      ({x | ∀ T, row x T ≤ c T} ∩ {x | ∀ v, col x v ≤ g v})
    have hcompact : IsCompact K := by
      apply isCompact_Icc.inter_right
      apply IsClosed.inter
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun T ↦ isClosed_le
          (continuous_finsetSum _ fun v _ ↦ continuous_apply (T, v)) continuous_const
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun v ↦ isClosed_le
          (continuous_finsetSum _ fun T _ ↦ continuous_apply (T, v)) continuous_const
    have hnonempty : K.Nonempty := by
      refine ⟨fun _ ↦ 0, ⟨le_rfl, fun p ↦ ?_⟩, ?_, ?_⟩
      · dsimp [cap]; split <;> first | exact hc _ | exact le_rfl
      · simpa [row] using hc
      · simpa [col] using hg
    have hcont : Continuous total :=
      continuous_finsetSum _ fun v _ ↦ continuous_finsetSum _ fun T _ ↦ continuous_apply (T, v)
    obtain ⟨x₀, hx₀, hmax₀⟩ := hcompact.exists_isMaxOn hnonempty hcont.continuousOn
    -- Break ties by inclusion of deficient sets, so local transfers suffice.
    let Opt : Set M := {x | x ∈ K ∧ total x = total x₀}
    let D (x : M) := Finset.univ.filter (fun v ↦ col x v < g v)
    obtain ⟨x, hxopt, hDmax⟩ := Set.Finite.exists_maximalFor' D Opt
      (Set.toFinite _) ⟨x₀, hx₀, rfl⟩
    obtain ⟨hx, hopt⟩ : x ∈ K ∧ total x = total x₀ := hxopt
    have hrow := hx.2.1
    have hcol := hx.2.2
    have hpos (T : Finset V) (v : V) : 0 ≤ x (T, v) := hx.1.1 _
    have hout (T : Finset V) (v : V) (hv : v ∉ T) : x (T, v) = 0 :=
      le_antisymm (by simpa [cap, hv] using hx.1.2 (T, v)) (hpos T v)
    have hdef (z : M) (v : V) : v ∈ D z ↔ col z v < g v := by simp [D]
    -- Perturb one row; every column changes by its component of d.
    have move (T : Finset V) (d : V → ℝ)
        (hn : ∀ v, 0 ≤ x (T, v) + d v) (hs : ∀ v ∉ T, d v = 0)
        (hr : row x T + ∑ v, d v ≤ c T) (hv : ∀ v, col x v + d v ≤ g v) :
        ∃ y ∈ K, (∀ v, col y v = col x v + d v) ∧ total y = total x + ∑ v, d v := by
      as_aux_lemma =>
        let y : M := fun p ↦ x p + if p.1 = T then d p.2 else 0
        have hym (v) : col y v = col x v + d v := by simp [y, col, Finset.sum_add_distrib]
        have hyn (R v) : 0 ≤ y (R, v) := by
          by_cases h : R = T
          · subst R; simpa [y] using hn v
          · simpa [y, h] using hpos R v
        have hyr (R) : row y R ≤ c R := by
          by_cases h : R = T
          · subst R; simpa [y, row, Finset.sum_add_distrib] using hr
          · simpa [y, row, h] using hrow R
        refine ⟨y, ⟨⟨fun p ↦ hyn p.1 p.2, ?_⟩, hyr, fun v ↦ (hym v).le.trans (hv v)⟩, hym, ?_⟩
        · rintro ⟨R, v⟩
          by_cases he : v ∈ R
          · simp only [cap, he, if_true]
            exact (Finset.single_le_sum (fun w _ ↦ hyn R w) (Finset.mem_univ v)).trans (hyr R)
          · by_cases h : R = T
            · subst R; simp [cap, he, y, hs v he, hout T v he]
            · simp [cap, he, y, h, hout R v he]
        · simp only [total, hym, Finset.sum_add_distrib]
    have full (T : Finset V) (v : V) (hv : v ∈ T) (hD : v ∈ D x) : row x T = c T := by
      as_aux_lemma =>
        apply le_antisymm (hrow T)
        by_contra! hslack
        let b := min (c T - row x T) (g v - col x v)
        have hb : 0 < b := lt_min (sub_pos.mpr hslack) (sub_pos.mpr ((hdef x v).mp hD))
        have hb₁ : b ≤ c T - row x T := min_le_left ..
        have hb₂ : b ≤ g v - col x v := min_le_right ..
        let d (u : V) := if u = v then b else 0
        have hsum : ∑ u, d u = b := by simp [d]
        obtain ⟨y, hy, _, ht⟩ := move T d (fun u ↦ add_nonneg (hpos T u)
          (by dsimp [d]; split <;> first | exact hb.le | exact le_rfl))
          (fun u hu ↦ by
            have huv : u ≠ v := fun e ↦ hu (e ▸ hv)
            simp [d, huv]) (by rw [hsum]; linarith)
          (fun u ↦ by
            by_cases he : u = v
            · subst u; simp only [d, if_true]; linarith
            · simpa [d, he] using hcol u)
        have hle : total y ≤ total x₀ := hmax₀ hy
        rw [hsum] at ht
        linarith
    have confined (T : Finset V) (v : V) (hv : v ∈ T) (hvD : v ∈ D x)
        (w : V) (hwD : w ∉ D x) : x (T, w) = 0 := by
      as_aux_lemma =>
        by_contra hne
        have hwpos := lt_of_le_of_ne (hpos T w) (Ne.symm hne)
        have hw : w ∈ T := by by_contra hw; exact hne (hout T w hw)
        have hvw : v ≠ w := fun h ↦ hwD (h ▸ hvD)
        have hgpos := sub_pos.mpr ((hdef x v).mp hvD)
        let b := min ((g v - col x v)/2) (x (T, w))
        have hb : 0 < b := lt_min (half_pos hgpos) hwpos
        have hbv : b < g v - col x v := (min_le_left ..).trans_lt (half_lt_self hgpos)
        have hbw : b ≤ x (T, w) := min_le_right ..
        let d (u : V) := (if u = v then b else 0) - (if u = w then b else 0)
        have hsum : ∑ u, d u = 0 := by simp [d, Finset.sum_sub_distrib]
        have hdv : d v = b := by simp [d, hvw]
        have hdw : d w = -b := by simp [d, hvw.symm]
        have hd0 (u : V) (h₁ : u ≠ v) (h₂ : u ≠ w) : d u = 0 := by simp [d, h₁, h₂]
        have hn (u) : 0 ≤ x (T, u) + d u := by
          by_cases h₁ : u = v
          · subst u; rw [hdv]; exact add_nonneg (hpos T v) hb.le
          by_cases h₂ : u = w
          · subst u; rw [hdw]; linarith
          simpa [hd0 u h₁ h₂] using hpos T u
        have hvc (u) : col x u + d u ≤ g u := by
          by_cases h₁ : u = v
          · subst u; rw [hdv]; linarith
          by_cases h₂ : u = w
          · subst u; rw [hdw]; linarith [hcol w]
          simpa [hd0 u h₁ h₂] using hcol u
        obtain ⟨y, hy, hyc, hyt⟩ := move T d hn
          (fun u hu ↦ hd0 u (fun e ↦ hu (e ▸ hv)) (fun e ↦ hu (e ▸ hw)))
          (by simpa [hsum] using hrow T) hvc
        have hyopt : y ∈ Opt := ⟨hy, by simpa [hsum, hopt] using hyt⟩
        have hmono : D x ⊆ D y := by
          intro u hu
          apply (hdef y u).2
          rw [hyc]
          by_cases h₁ : u = v
          · subst u; rw [hdv]; linarith
          have h₂ : u ≠ w := fun e ↦ hwD (e ▸ hu)
          simpa [hd0 u h₁ h₂] using (hdef x u).1 hu
        apply hwD (hDmax hyopt hmono ?_)
        apply (hdef y w).2
        rw [hyc, hdw]
        linarith [hcol w]
    have noDef : ¬ (D x).Nonempty := by
      as_aux_lemma =>
        intro hD
        have hlt : ∑ v ∈ D x, col x v < ∑ v ∈ D x, g v :=
          Finset.sum_lt_sum_of_nonempty hD fun v hv ↦ (hdef x v).1 hv
        have hcut := hcuts (D x)
        have hbound : (∑ T, if ∃ v ∈ D x, v ∈ T then c T else 0) ≤
            ∑ v ∈ D x, col x v := by
          dsimp only [col]
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro T _
          split
          · rename_i h
            obtain ⟨v, hvD, hv⟩ := h
            rw [← full T v hv hvD]
            exact (Finset.sum_subset (Finset.subset_univ (D x))
              (fun w _ hw ↦ confined T v hv hvD w hw)).ge
          · exact Finset.sum_nonneg fun w _ ↦ hpos T w
        exact (not_lt_of_ge (hcut.trans ((Finset.sum_filter ..).le.trans hbound))) hlt
    refine ⟨fun T v ↦ x (T, v), fun T v _ ↦ hpos T v, ?_, ?_⟩
    · intro T
      exact (Finset.sum_le_univ_sum_of_nonneg (fun v ↦ hpos T v)).trans (hrow T)
    · intro v
      calc
        _ = col x v := Finset.sum_subset (Finset.subset_univ _)
          (fun T _ hT ↦ hout T v (fun h ↦ hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        _ = g v := le_antisymm (hcol v) (le_of_not_gt fun h ↦ noDef ⟨v, (hdef x v).2 h⟩)
  have splitRow (s : Finset V) (a : V → ℝ)
      {A : Set ℝ} (hA : NullMeasurableSet A volume) (hAunit : A ⊆ Set.Icc 0 1)
      (ha : ∀ v ∈ s, 0 ≤ a v) (hcap : ∑ v ∈ s, a v ≤ volume.real A) :
      ∃ B : V → Set ℝ, (s : Set V).PairwiseDisjoint B ∧
        ∀ v ∈ s, B v ⊆ A ∧ NullMeasurableSet (B v) volume ∧ volume.real (B v) = a v := by
    induction s using Finset.induction_on generalizing A with
    | empty => exact ⟨fun _ ↦ ∅, by simp, by simp⟩
    | @insert v s hv ih =>
      rw [Finset.sum_insert hv] at hcap
      have has (w) (hw : w ∈ s) := ha w (Finset.mem_insert_of_mem hw)
      have hle : a v ≤ volume.real A := by
        linarith [Finset.sum_nonneg has]
      obtain ⟨c, _, B, rfl, hBA, hm, he⟩ :=
        ExactPaletteSubset hA hAunit (ha v (Finset.mem_insert_self ..)) hle
      let D := A \ Set.Icc 0 c
      have hfin := measure_ne_top_of_subset hAunit
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      have hcut := measureReal_inter_add_sdiff (μ := volume) (s := A)
        (t := Set.Icc 0 c) measurableSet_Icc hfin
      have hrest : ∑ w ∈ s, a w ≤ volume.real D := by dsimp [D]; linarith
      obtain ⟨C, hd, hC⟩ := ih (hA.diff measurableSet_Icc.nullMeasurableSet)
        (Set.sdiff_subset.trans hAunit) has hrest
      let F (w : V) := if w = v then A ∩ Set.Icc 0 c else C w
      have hsep (w) (hw : w ∈ s) : Disjoint (A ∩ Set.Icc 0 c) (C w) :=
        Set.disjoint_left.mpr fun _ hx hy ↦ ((hC w hw).1 hy).2 hx.2
      refine ⟨F, ?_, ?_⟩
      · intro i hi j hj hij
        change Disjoint (F i) (F j)
        by_cases hiv : i = v
        · subst i
          have hj' := Finset.mem_of_mem_insert_of_ne hj hij.symm
          simpa [F, hij.symm] using hsep j hj'
        · have hi' := Finset.mem_of_mem_insert_of_ne hi hiv
          by_cases hjv : j = v
          · subst j
            simpa [F, hiv] using (hsep i hi').symm
          · have hj' := Finset.mem_of_mem_insert_of_ne hj hjv
            simpa [F, hiv, hjv, Function.onFun] using hd hi' hj' hij
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · simpa [F] using And.intro hBA (And.intro hm he)
        · have hwv : w ≠ v := fun e ↦ hv (e ▸ hw)
          simpa [F, hwv] using And.intro ((hC w hw).1.trans Set.sdiff_subset) (hC w hw).2
  obtain ⟨a, ha, hcap, hfill⟩ := allocation
  choose B hdis hB using fun T ↦
    splitRow T (a T) (hm T) (hunit' T) (ha T) (hcap T)
  have eligible {T : Finset V} {v : V} (h : T ∈ rows v) : v ∈ T := (Finset.mem_filter.mp h).2
  let P (v : V) := ⋃ T ∈ rows v, B T v
  refine ⟨P, ?_, ?_⟩
  · intro v w hvw
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨T, hv, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨U, hw, hy⟩ := Set.mem_iUnion₂.mp hy
    by_cases he : T = U
    · subst U
      exact Set.disjoint_left.mp (hdis T (eligible hv) (eligible hw) hvw) hx hy
    · exact Set.disjoint_left.mp (hd he) ((hB T v (eligible hv)).1 hx) ((hB U w (eligible hw)).1 hy)
  · intro v
    refine ⟨?_, .iUnion fun T ↦ .iUnion fun hv ↦ (hB T v (eligible hv)).2.1, ?_⟩
    · intro x hx
      obtain ⟨T, hv, hx⟩ := Set.mem_iUnion₂.mp hx
      exact (((hB T v (eligible hv)).1 hx).2 v).mp (eligible hv)
    · change volume.real (⋃ T ∈ rows v, B T v) = g v
      rw [measureReal_biUnion_finset₀ (h := fun T hT ↦
        measure_ne_top_of_subset (hB T v (eligible hT)).1 (hfin T)), ← hfill v]
      · exact Finset.sum_congr rfl fun T hT ↦ (hB T v (eligible hT)).2.2
      · intro T hT U hU hne
        exact ((hd hne).mono (hB T v (eligible hT)).1 (hB U v (eligible hU)).1).aedisjoint
      · exact fun T hT ↦ (hB T v (eligible hT)).2.1
