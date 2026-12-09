import Tablet.Demand
import Tablet.FractionalColoring
import Tablet.PaletteCellPartition
import Tablet.MeasurableHall
import Tablet.CliquePaletteTraceMasses
import Tablet.CouplePaletteTraceMasses

open MeasureTheory
open scoped Classical

-- [TABLET NODE: GlueColoringsOnClique]
theorem GlueColoringsOnClique {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : Demand V) (S T : Set V) (hcover : S ∪ T = Set.univ)
    (hK : G.IsClique (S ∩ T))
    (hsep : ∀ ⦃u v⦄, u ∈ S \ T → v ∈ T \ S → ¬ G.Adj u v)
    (φ : FractionalColoring (G.induce S)) (ψ : FractionalColoring (G.induce T))
    (hφ : ∀ x, volume.real (φ.colors x) = (f.val x.val : ℝ))
    (hψ : ∀ x, volume.real (ψ.colors x) = (f.val x.val : ℝ)) :
    ∃ χ : FractionalColoring G, ∀ x, volume.real (χ.colors x) = (f.val x : ℝ) := by
-- BODY
  classical
  let l (j : ↥(S ∩ T)) : S := ⟨j.val, j.property.1⟩
  let r (j : ↥(S ∩ T)) : T := ⟨j.val, j.property.2⟩
  have hcl : Pairwise (fun j k : ↥(S ∩ T) ↦ G.Adj j.val k.val) :=
    fun j k h ↦ hK j.property k.property (fun e ↦ h (Subtype.ext e))
  obtain ⟨a, s, _, ha, ha1, hav, hai, has, hsm⟩ := CliquePaletteTraceMasses φ l hcl
  obtain ⟨b, t, _, hb, _, hbv, hbi, hbt, htm⟩ := CliquePaletteTraceMasses ψ r hcl
  have hm (k : Option ↥(S ∩ T)) :
      (∑ i, if s i = k then a i else 0) = ∑ j, if t j = k then b j else 0 := by
    rw [hsm, htm]
    cases k <;> simp [hφ, hψ, l, r]
  obtain ⟨w, hw, hrow, hcol, hmatch⟩ := CouplePaletteTraceMasses a b s t ha hb hm
  let E := Finset S × Finset T
  have htotal : ∑ p, w p = 1 := by simp only [Fintype.sum_prod_type, hrow, ha1]
  let I := Set.Icc (0 : ℝ) 1
  have hI : volume.real I = 1 := by simp [I, Real.volume_real_Icc]
  have hIf : volume I ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hall (F : Finset E) : (∑ p ∈ F, w p) ≤ volume.real (⋃ _ ∈ F, I) := by
    rcases F.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · have he : (⋃ _ ∈ F, I) = I :=
        Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.iUnion_subset fun _ ↦ Set.Subset.rfl)
          (Set.subset_iUnion_of_subset p (Set.subset_iUnion_of_subset hp Set.Subset.rfl))
      rw [he, hI, ← htotal]
      exact Finset.sum_le_univ_sum_of_nonneg hw
  obtain ⟨D, hDd, hD⟩ := MeasurableHall (fun _ : E ↦ I)
    (fun _ ↦ measurableSet_Icc.nullMeasurableSet) (fun _ ↦ Set.Subset.rfl) w hw hall
  let B (p : E) := if w p = 0 then ∅ else D p
  have hBD (p : E) : B p ⊆ D p := by dsimp only [B]; split <;> simp
  have hBu (p : E) := (hBD p).trans (hD p).1
  have hBm (p : E) : NullMeasurableSet (B p) volume := by
    dsimp only [B]; split <;> first | exact MeasurableSet.empty.nullMeasurableSet | exact (hD p).2.1
  have hBw (p : E) : volume.real (B p) = w p := by
    by_cases e : w p = 0
    · simp [B, e]
    · simpa [B, e] using (hD p).2.2
  have hBd : Pairwise fun p q ↦ Disjoint (B p) (B q) :=
    fun p q hpq ↦ (hDd hpq).mono (hBD p) (hBD q)
  -- On a nonzero piece, membership in the union pattern can be read from either side.
  let mem (p : E) (v : V) : Prop :=
    (∃ h : v ∈ S, (⟨v, h⟩ : S) ∈ p.1) ∨ (∃ h : v ∈ T, (⟨v, h⟩ : T) ∈ p.2)
  have leftMem (p : E) (hp : w p ≠ 0) (v : S) : mem p v.val ↔ v ∈ p.1 := by
    obtain ⟨e, h₁, h₂⟩ := hmatch p hp
    refine ⟨?_, fun h ↦ Or.inl ⟨v.property, h⟩⟩
    rintro (⟨_, h⟩ | ⟨hv, h⟩)
    · exact h
    · let j : ↥(S ∩ T) := ⟨v.val, v.property, hv⟩
      exact (has _ h₁ j).mp (e.trans ((hbt _ h₂ j).mpr h))
  have rightMem (p : E) (hp : w p ≠ 0) (v : T) : mem p v.val ↔ v ∈ p.2 := by
    obtain ⟨e, h₁, h₂⟩ := hmatch p hp
    refine ⟨?_, fun h ↦ Or.inr ⟨v.property, h⟩⟩
    rintro (⟨hv, h⟩ | ⟨_, h⟩)
    · let j : ↥(S ∩ T) := ⟨v.val, hv, v.property⟩
      exact (hbt _ h₂ j).mp (e.symm.trans ((has _ h₁ j).mpr h))
    · exact h
  have covered (v : V) : v ∈ S ∨ v ∈ T := by
    change v ∈ S ∪ T
    rw [hcover]
    trivial
  have side {u v : V} (h : G.Adj u v) : (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) := by
    by_cases us : u ∈ S
    · by_cases vs : v ∈ S
      · exact Or.inl ⟨us, vs⟩
      · have vt := (covered v).resolve_left vs
        by_cases ut : u ∈ T
        · exact Or.inr ⟨ut, vt⟩
        · exact False.elim (hsep ⟨us, ut⟩ ⟨vt, vs⟩ h)
    · have ut := (covered u).resolve_left us
      by_cases vt : v ∈ T
      · exact Or.inr ⟨ut, vt⟩
      · exact False.elim (hsep ⟨(covered v).resolve_right vt, vt⟩ ⟨ut, us⟩ h.symm)
  let sel (v : V) := Finset.univ.filter (fun p : E ↦ mem p v)
  let P (v : V) := ⋃ p ∈ sel v, B p
  have hPu (v : V) : P v ⊆ I :=
    Set.iUnion_subset fun p ↦ Set.iUnion_subset fun _ ↦ hBu p
  have hPm (v : V) : NullMeasurableSet (P v) volume :=
    .iUnion fun p ↦ .iUnion fun _ ↦ hBm p
  have hPd {u v : V} (h : G.Adj u v) : Disjoint (P u) (P v) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hu, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨q, hv, hy⟩ := Set.mem_iUnion₂.mp hy
    by_cases e : p = q
    · subst q
      have hp : w p ≠ 0 := fun hz ↦ by simp [B, hz] at hx
      have hU := (Finset.mem_filter.mp hu).2
      have hV := (Finset.mem_filter.mp hv).2
      rcases side h with ⟨us, vs⟩ | ⟨ut, vt⟩
      · exact hai _ (hmatch p hp).2.1 _ ((leftMem p hp ⟨u, us⟩).mp hU)
          _ ((leftMem p hp ⟨v, vs⟩).mp hV) h
      · exact hbi _ (hmatch p hp).2.2 _ ((rightMem p hp ⟨u, ut⟩).mp hU)
          _ ((rightMem p hp ⟨v, vt⟩).mp hV) h
    · exact Set.disjoint_left.mp (hBd e) hx hy
  refine ⟨⟨P, hPu, hPm, fun _ _ ↦ hPd⟩, ?_⟩
  intro v
  change volume.real (⋃ p ∈ sel v, B p) = _
  rw [measureReal_biUnion_finset₀ (fun _ _ _ _ e ↦ (hBd e).aedisjoint)
    (fun p _ ↦ hBm p) (fun p _ ↦ measure_ne_top_of_subset (hBu p) hIf)]
  simp only [sel, Finset.sum_filter, hBw]
  rcases covered v with hs | ht
  · let u : S := ⟨v, hs⟩
    calc
      _ = ∑ p : E, if u ∈ p.1 then w p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases e : w p = 0
        · simp [e]
        · simp only [show mem p v ↔ u ∈ p.1 from leftMem p e u]
      _ = ∑ i, if u ∈ i then a i else 0 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        by_cases e : u ∈ i <;> simp [e, hrow]
      _ = _ := (hav u).trans (hφ u)
  · let u : T := ⟨v, ht⟩
    calc
      _ = ∑ p : E, if u ∈ p.2 then w p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases e : w p = 0
        · simp [e]
        · simp only [show mem p v ↔ u ∈ p.2 from rightMem p e u]
      _ = ∑ j, if u ∈ j then b j else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : u ∈ j <;> simp [e, hcol]
      _ = _ := (hbv u).trans (hψ u)
