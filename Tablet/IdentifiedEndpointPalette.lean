import Tablet.MinimumBrooksCounterexample
import Tablet.TrimFractionalColoring
import Tablet.AvailablePalette
import Mathlib.Logic.Embedding.Set

open MeasureTheory
open scoped Classical

-- [TABLET NODE: IdentifiedEndpointPalette]
theorem IdentifiedEndpointPalette {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (S : Set V) [Fintype S]
    (u w : V) (hne : u ≠ w) (_hnad : ¬ G.Adj u w) (hu : u ∉ S) (hw : w ∉ S)
    (M : ℚ) (hM : ((Finset.univ.filter (fun x : S ↦ G.Adj u x.val ∨ G.Adj w x.val)).card : ℚ)
      + 1 / 2 ≤ M) :
    ∃ φ : FractionalColoring (G.induce S),
      (∀ x, volume.real (φ.colors x) = (f.val x.val : ℝ)) ∧
      ∃ C : Set ℝ, NullMeasurableSet C volume ∧ C ⊆ AvailablePalette φ u ∩ AvailablePalette φ w ∧
        volume.real C = (1 / 2 : ℝ) / (M : ℝ) := by
-- BODY
  classical
  let N := Finset.univ.filter (fun x : S ↦ G.Adj u x.val ∨ G.Adj w x.val)
  let H : SimpleGraph (Option S) :=
    { Adj := fun a b ↦ match a, b with
        | some x, some y => G.Adj x.val y.val
        | none, some y => G.Adj u y.val ∨ G.Adj w y.val
        | some x, none => G.Adj u x.val ∨ G.Adj w x.val
        | none, none => False
      symm := ⟨by rintro (_ | x) (_ | y) hxy <;> first | exact hxy | exact hxy.symm⟩
      loopless := ⟨by rintro (_ | x); exact id; exact G.loopless.irrefl x.val⟩ }
  let embed (v : V) (hv : v ∉ S) : Option S ↪ V :=
    (Function.Embedding.subtype (· ∈ S)).optionElim v (by
      rintro ⟨x, rfl⟩
      exact hv x.property)
  have smaller : Fintype.card (Option S) < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective _ (embed u hu).injective
    intro surj
    obtain ⟨_ | x, hx⟩ := surj w
    · exact hne hx
    · exact hw ((show x.val = w from hx) ▸ x.property)
  have dSome (x : S) : H.degree (some x) ≤ G.degree x.val := by
    let v := if G.Adj u x.val then u else w
    have hv : v ∉ S := by dsimp [v]; split <;> assumption
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn (embed v hv) _ (embed v hv).injective.injOn
    rintro (_ | y) hy
    · have hy' : G.Adj u x.val ∨ G.Adj w x.val := (H.mem_neighborFinset _ _).mp hy
      apply (G.mem_neighborFinset _ _).mpr
      change G.Adj x.val v
      dsimp [v]
      split <;> rename_i hx
      · exact hx.symm
      · exact (hy'.resolve_left hx).symm
    · exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy)
  have dNone : H.degree none = N.card := by
    have eqN : H.neighborFinset none = N.map Function.Embedding.some := by
      ext y
      cases y with
      | none => simp
      | some x =>
        rw [H.mem_neighborFinset]
        simp [N, H]
    rw [← H.card_neighborFinset_eq_degree, eqN, Finset.card_map]
  change (N.card : ℚ) + 1 / 2 ≤ M at hM
  have half : (1 / 2 : ℚ) ≤ M := by linarith only [hM, Nat.cast_nonneg (α := ℚ) N.card]
  have pos : 0 < M := by linarith only [half]
  let g : Demand (Option S) := ⟨Option.elim' ((1/2)/M) (fun x ↦ f.val x.val), by
    rintro (_ | x)
    · exact ⟨div_nonneg (by norm_num) pos.le, (div_le_one pos).mpr half⟩
    · exact f.property x.val⟩
  have newHalf : g.val none ≤ (1/2) / ((H.degree none : ℚ) + 1/2) := by
    rw [dNone]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hM
  have vertex (y : Option S) : g.val y ≤ 1 / ((H.degree y : ℚ) + 1/2) := by
    cases y with
    | none => exact newHalf.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    | some x =>
      exact (h.admissible.1 x.val).trans (one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr (dSome x)) le_rfl))
  have admiss : AdmissibleBrooksDemand H g := by
    refine ⟨vertex, fun K hK ↦ ?_⟩
    by_cases hz : none ∈ K
    · let k := (K.erase none).card
      have below (y : Option S) (hy : y ∈ K) : k ≤ H.degree y := by
        have hsub : K.erase y ⊆ H.neighborFinset y := by
          intro z hz'
          obtain ⟨hne', hzK⟩ := Finset.mem_erase.mp hz'
          exact (H.mem_neighborFinset _ _).mpr (hK hy hzK hne'.symm)
        simpa only [k, Finset.card_erase_of_mem hz, Finset.card_erase_of_mem hy,
          H.card_neighborFinset_eq_degree] using Finset.card_le_card hsub
      have den (y : Option S) (hy : y ∈ K) : (k : ℚ) + 1/2 ≤ (H.degree y : ℚ) + 1/2 :=
        add_le_add (Nat.cast_le.mpr (below y hy)) le_rfl
      have hsum : (K.erase none).sum g.val ≤ k * (1 / ((k : ℚ) + 1/2)) := by
        simpa only [nsmul_eq_mul, k] using Finset.sum_le_card_nsmul (K.erase none) g.val
          (1 / ((k : ℚ) + 1/2)) (fun y hy ↦ (vertex y).trans
            (one_div_le_one_div_of_le (by positivity) (den y (Finset.mem_of_mem_erase hy))))
      rw [← Finset.sum_erase_add _ _ hz]
      refine (add_le_add hsum (newHalf.trans (div_le_div_of_nonneg_left
        (by norm_num) (by positivity) (den none hz)))).trans ?_
      rw [mul_one_div, ← add_div, div_self (by positivity : (k : ℚ) + 1/2 ≠ 0)]
    · let e := embed u hu
      have old : G.IsClique (K.map e : Set V) := by
        intro a ha b hb hab
        obtain ⟨_ | x, hx, rfl⟩ := Finset.mem_map.mp ha
        · exact (hz hx).elim
        obtain ⟨_ | y, hy, rfl⟩ := Finset.mem_map.mp hb
        · exact (hz hy).elim
        exact hK hx hy (fun he ↦ hab (congrArg e he))
      have bound := h.admissible.2 _ old
      rw [Finset.sum_map] at bound
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) bound
      rintro (_ | x) hx
      · exact (hz hx).elim
      · rfl
  obtain ⟨ψ, hψ⟩ := h.smaller smaller H g admiss
  obtain ⟨χ, hχ⟩ := TrimFractionalColoring g ψ hψ
  let φ : FractionalColoring (G.induce S) :=
    { colors := fun x ↦ χ.colors (some x)
      in_unit := fun x ↦ χ.in_unit (some x)
      measurable := fun x ↦ χ.measurable (some x)
      adj_disjoint := fun {x y} hxy ↦ χ.adj_disjoint (show H.Adj (some x) (some y) from hxy) }
  have avail (v : V) (inc : ∀ x : S, G.Adj v x.val → H.Adj none (some x)) :
      χ.colors none ⊆ AvailablePalette φ v := by
    intro t ht
    refine ⟨χ.in_unit _ ht, ?_⟩
    intro hbad
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hbad
    obtain ⟨hadj, hmem⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (χ.adj_disjoint (inc x hadj)) ht hmem
  refine ⟨φ, fun x ↦ (hχ (some x)).2, χ.colors none, χ.measurable none,
    Set.subset_inter (avail u fun _ ↦ Or.inl) (avail w fun _ ↦ Or.inr), ?_⟩
  rw [(hχ none).2]
  change (((1/2 : ℚ)/M : ℚ) : ℝ) = _
  push_cast
  rfl
