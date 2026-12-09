import Tablet.BaseCliqueIncidences
import Tablet.MinimumBrooksCounterexample
import Tablet.AvailablePaletteMeasure
import Tablet.MeasurableHall
import Tablet.GlueFractionalColoring

open MeasureTheory
open scoped Classical

-- [TABLET NODE: ExtractionPaletteOverlap]
theorem ExtractionPaletteOverlap {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ y, f.val y = 1 / ((G.degree y : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) {u v z : V} (hv : v ∈ K)
    (_hn : ¬ G.Adj u v) (_hu : u ∈ (BaseCliqueNeighbors G K).2)
    (_count : G.minDegree + 1 - K.card - (BaseCliqueNeighbors G K).1.card ≤
      (K.filter (G.Adj u)).card) (hz : z ∈ K.filter (G.Adj u)) :
    let X := insert v (K.filter (G.Adj u))
    let (A, U) := BaseCliqueNeighbors G K
    let ℓ := G.minDegree + 1 - K.card - A.card
    ∀ (φ : FractionalColoring (G.induce (X : Set V)ᶜ)),
      (∀ y, volume.real (φ.colors y) = (f.val y.val : ℝ)) →
      let p (y : V) := if hy : y ∉ X then φ.colors ⟨y, hy⟩ else ∅
      let C (x : V) := ⋃ y ∈ U.filter (G.Adj x), p y
      ((ℓ : ℝ) - 1 / 2) * (f.val v : ℝ) < volume.real (C v ∩ C z) := by
-- BODY
  classical
  intro X
  let A := (BaseCliqueNeighbors G K).1
  let U := (BaseCliqueNeighbors G K).2
  let ℓ := G.minDegree + 1 - K.card - A.card
  let S := (X : Set V)ᶜ
  intro φ hφ
  let p (y : V) := if hy : y ∉ X then φ.colors ⟨y, hy⟩ else ∅
  let C (x : V) := ⋃ y ∈ U.filter (G.Adj x), p y
  change ((ℓ : ℝ) - 1 / 2) * (f.val v : ℝ) < volume.real (C v ∩ C z)
  have vX : v ∈ X := Finset.mem_insert_self ..
  have zX : z ∈ X := Finset.mem_insert_of_mem hz
  have XK : X ⊆ K := Finset.insert_subset hv (Finset.filter_subset ..)
  let a : ℝ := 1 / ((G.minDegree : ℝ) + 1 / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have prod : ((G.minDegree : ℝ) + 1 / 2) * a = 1 := by
    dsimp [a]; field_simp
  have tight (y : V) : (f.val y : ℝ) = 1 / ((G.degree y : ℝ) + 1 / 2) := by
    rw [ht]; push_cast; rfl
  have small (y : V) : (f.val y : ℝ) ≤ a := by
    rw [tight]
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add (Nat.cast_le.mpr (G.minDegree_le_degree y)) le_rfl)
  have onX (x : V) (hx : x ∈ X) : (f.val x : ℝ) = a := by
    rw [tight, hK.degree_eq x (XK hx)]
  have fin {B : Set ℝ} (hb : B ⊆ Set.Icc 0 1) : volume B ≠ ⊤ :=
    measure_ne_top_of_subset hb (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let L (x : X) := AvailablePalette φ x.val
  have unit (x : X) : L x ⊆ Set.Icc 0 1 := Set.sdiff_subset
  have list (x : X) : ((X.card : ℝ) - 1 / 2) * a ≤ volume.real (L x) := by
    as_aux_lemma =>
      let N := Finset.univ.filter (fun y : S ↦ G.Adj x.val y.val)
      let M := N.map (Function.Embedding.subtype (· ∈ S))
      have dis : Disjoint M (X.erase x.val) := by
        apply Finset.disjoint_left.mpr
        intro y hy he
        obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hy
        exact t.property (Finset.mem_erase.mp he).2
      have sub : M ∪ X.erase x.val ⊆ G.neighborFinset x.val := by
        intro y hy
        apply (G.mem_neighborFinset ..).2
        rcases Finset.mem_union.mp hy with hm | he
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hm
          exact (Finset.mem_filter.mp ht).2
        · obtain ⟨hn, hy⟩ := Finset.mem_erase.mp he
          exact hK.clique (XK x.property) (XK hy) hn.symm
      have hc := Finset.card_le_card sub
      rw [Finset.card_union_of_disjoint dis, G.card_neighborFinset_eq_degree,
        hK.degree_eq _ (XK x.property)] at hc
      have hm : M.card = N.card := Finset.card_map ..
      have he := Finset.card_erase_add_one x.property
      have hc' : N.card + X.card ≤ G.minDegree + 1 := by omega
      have hr : (N.card : ℝ) + X.card ≤ (G.minDegree : ℝ) + 1 := by exact_mod_cast hc'
      have sum : N.sum (fun y ↦ volume.real (φ.colors y)) ≤ N.card * a := by
        apply (Finset.sum_le_card_nsmul N _ a ?_).trans_eq (nsmul_eq_mul ..)
        intro y _
        exact (hφ y).le.trans (small y.val)
      have hb := (AvailablePaletteMeasure φ x.val).2
      change 1 - N.sum _ ≤ volume.real (L x) at hb
      nlinarith only [sum, hb, mul_le_mul_of_nonneg_right hr ha.le, prod]
  have full : volume.real (⋃ x : X, L x) < X.card * a := by
    as_aux_lemma =>
      by_contra! hallFull
      apply h.uncolorable
      have hall (T : Finset X) : (∑ _x ∈ T, a) ≤ volume.real (⋃ x ∈ T, L x) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        by_cases he : T = Finset.univ
        · simpa [he] using hallFull
        rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · simp
        have hc : T.card + 1 ≤ X.card := by
          simpa only [Fintype.card_coe] using Nat.succ_le_of_lt (T.card_lt_iff_ne_univ.mpr he)
        have hr : (T.card : ℝ) + 1 ≤ X.card := by exact_mod_cast hc
        exact (mul_le_mul_of_nonneg_right (by linarith only [hr] : (T.card : ℝ) ≤ X.card - 1/2)
          ha.le).trans ((list x).trans (measureReal_mono (Set.subset_iUnion₂_of_subset x hx le_rfl)
          (fin (Set.iUnion_subset fun y ↦ Set.iUnion_subset fun _ ↦ unit y))))
      obtain ⟨P, sep, spec⟩ := MeasurableHall L (fun x ↦ (AvailablePaletteMeasure φ x.val).1)
        unit (fun _ ↦ a) (fun _ ↦ ha.le) hall
      let idx (x : (Sᶜ : Set V)) : X := ⟨x.val, not_not.mp x.property⟩
      let ψ : FractionalColoring (G.induce Sᶜ) :=
        { colors := fun x ↦ P (idx x)
          in_unit := fun x ↦ (spec _).1.trans (unit (idx x))
          measurable := fun x ↦ (spec _).2.1
          adj_disjoint := fun {x y} hxy ↦ sep (fun e : idx x = idx y ↦
            hxy.ne (Subtype.ext (congrArg (fun w : X ↦ w.val) e))) }
      obtain ⟨θ, ho, hi⟩ := GlueFractionalColoring φ ψ (fun x ↦ (spec (idx x)).1)
      refine ⟨θ, fun y ↦ ?_⟩
      by_cases hy : y ∈ S
      · rw [ho ⟨y, hy⟩, hφ]
      · rw [hi ⟨y, hy⟩, onX _ (not_not.mp hy)]
        exact (spec (idx ⟨y, hy⟩)).2.2.ge
  let D := (A ∪ K) \ X
  let B := ⋃ y ∈ D, p y
  have memA (y : V) : y ∈ A ↔ y ∉ K ∧ ∀ x ∈ K, G.Adj y x := by simp [A, BaseCliqueNeighbors]
  have memU (y : V) : y ∈ U ↔ y ∉ K ∧ (∃ x ∈ K, G.Adj y x) ∧
      ∃ x ∈ K, ¬ G.Adj y x := by simp [U, BaseCliqueNeighbors]
  have seen (x : V) (hx : x ∈ X) :
      (⋃ y : S, ⋃ (_ : G.Adj x y.val), φ.colors y) = B ∪ C x := by
    as_aux_lemma =>
      ext t
      simp only [Set.mem_iUnion, B, C, Set.mem_union, D, Finset.mem_sdiff,
        Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨y, hadj, ht⟩
        have hy : y.val ∉ X := y.property
        have hp : t ∈ p y.val := by simpa only [p, dif_pos hy] using ht
        by_cases hb : y.val ∈ A ∨ y.val ∈ K
        · exact Or.inl ⟨_, ⟨hb, hy⟩, hp⟩
        push Not at hb
        have hn : ¬ ∀ w ∈ K, G.Adj y.val w := fun hall ↦ hb.1 ((memA _).2 ⟨hb.2, hall⟩)
        push Not at hn
        exact Or.inr ⟨_, ⟨(memU _).2 ⟨hb.2, ⟨x, XK hx, hadj.symm⟩, hn⟩, hadj⟩, hp⟩
      · rintro (⟨y, ⟨hm, hy⟩, hp⟩ | ⟨y, ⟨hu, hadj⟩, hp⟩)
        · refine ⟨⟨y, hy⟩, ?_, by simpa only [p, dif_pos hy] using hp⟩
          rcases hm with ha | hk
          · exact ((memA _).1 ha).2 x (XK hx) |>.symm
          · exact hK.clique (XK hx) hk (fun e : x = y ↦ hy (e ▸ hx))
        · have hy : y ∉ X := fun h ↦ ((memU _).1 hu).1 (XK h)
          exact ⟨⟨y, hy⟩, hadj, by simpa only [p, dif_pos hy] using hp⟩
  have pu (y : V) : p y ⊆ Set.Icc 0 1 := by
    dsimp only [p]; split <;> first | exact φ.in_unit _ | exact Set.empty_subset _
  have bu : B ⊆ Set.Icc 0 1 := Set.iUnion_subset fun y ↦ Set.iUnion_subset fun _ ↦ pu y
  have cu (x : V) : C x ⊆ Set.Icc 0 1 := Set.iUnion_subset fun y ↦ Set.iUnion_subset fun _ ↦ pu y
  have eqLists : AvailablePalette φ v ∪ AvailablePalette φ z =
      Set.Icc 0 1 \ (B ∪ (C v ∩ C z)) := by
    unfold AvailablePalette
    rw [seen v vX, seen z zX]
    ext t; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hsub : AvailablePalette φ v ∪ AvailablePalette φ z ⊆ ⋃ x : X, L x :=
    Set.union_subset (Set.subset_iUnion L ⟨v, vX⟩) (Set.subset_iUnion L ⟨z, zX⟩)
  have hlt := (measureReal_mono hsub (fin (Set.iUnion_subset unit))).trans_lt full
  rw [eqLists] at hlt
  have hb : volume.real B ≤ D.card * a := by
    apply (measureReal_biUnion_finset_le D p).trans
    apply (Finset.sum_le_card_nsmul D _ a ?_).trans_eq (nsmul_eq_mul ..)
    intro y hy
    rw [show p y = φ.colors ⟨y, (Finset.mem_sdiff.mp hy).2⟩ by simp [p, (Finset.mem_sdiff.mp hy).2], hφ]
    exact small y
  have count : D.card + X.card + ℓ = G.minDegree + 1 := by
    have hs : X ⊆ A ∪ K := XK.trans Finset.subset_union_right
    have hd := Finset.card_sdiff_add_card_eq_card hs
    have dis : Disjoint A K := Finset.disjoint_left.mpr fun y hy ↦ ((memA y).1 hy).1
    rw [Finset.card_union_of_disjoint dis] at hd
    have hi : K.card + A.card ≤ G.minDegree + 1 := (BaseCliqueIncidences hK).1
    dsimp only [D, ℓ]; omega
  have cr : (D.card : ℝ) + X.card + ℓ = (G.minDegree : ℝ) + 1 := by exact_mod_cast count
  have diff := le_measureReal_sdiff (μ := volume) (s₁ := Set.Icc (0 : ℝ) 1)
    (fin (Set.union_subset bu (Set.inter_subset_left.trans (cu v))) :
      volume (B ∪ (C v ∩ C z)) ≠ ⊤)
  rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero] at diff
  have upper := measureReal_union_le (μ := volume) B (C v ∩ C z)
  rw [onX _ vX]
  nlinarith only [congrArg (· * a) cr, prod, hb, diff, upper, hlt]
