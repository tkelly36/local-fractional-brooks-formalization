import Tablet.BaseClique
import Tablet.AvailablePaletteMeasure
import Tablet.GlueFractionalColoring
import Tablet.InducedAdmissibleBrooksDemand
import Tablet.MinimumBrooksCounterexample
import Tablet.ThreeVertexListExtension
import Tablet.TrimFractionalColoring

open scoped Classical

-- [TABLET NODE: BaseCliqueThroughVertex]
theorem BaseCliqueThroughVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) {v : V} (hv : G.degree v = G.minDegree) :
    let K := insert v ((G.neighborFinset v).filter (fun u ↦ G.degree u = G.minDegree))
    BaseClique G K ∧ ∀ T : Finset V, BaseClique G T → v ∈ T → T = K := by
-- BODY
  classical
  let K := insert v ((G.neighborFinset v).filter (fun u ↦ G.degree u = G.minDegree))
  change BaseClique G K ∧ ∀ T : Finset V, BaseClique G T → v ∈ T → T = K
  have hmem (x : V) : x ∈ K ↔ x = v ∨ G.Adj v x ∧ G.degree x = G.minDegree := by
    simp [K]
  have hdeg (x : V) (hx : x ∈ K) : G.degree x = G.minDegree :=
    ((hmem x).mp hx).elim (fun hx ↦ hx.symm ▸ hv) And.right
  have hclique : G.IsClique (K : Set V) := by
    intro u hu w hw huw
    rcases (hmem u).mp hu with rfl | ⟨hvu, hdu⟩
    · exact (((hmem w).mp hw).resolve_left huw.symm).1
    rcases (hmem w).mp hw with rfl | ⟨hvw, hdw⟩
    · exact hvu.symm
    by_contra hnuw
    apply h.uncolorable
    let S : Set V := {x | ¬ (x = u ∨ x = v ∨ x = w)}
    let : Fintype S := @Subtype.fintype V (· ∈ S) (fun x ↦ Classical.propDecidable (x ∈ S)) _
    let g : Demand S := ⟨fun x ↦ f.val x.val, fun x ↦ f.property x.val⟩
    have hcard : Fintype.card S < Fintype.card V :=
      Fintype.card_subtype_lt (p := fun x ↦ x ∈ S) (x := v) (by simp [S])
    obtain ⟨φ, hφ⟩ := h.smaller hcard (G.induce S) g (InducedAdmissibleBrooksDemand h.admissible S)
    obtain ⟨ψ, hψ⟩ := TrimFractionalColoring g φ hφ
    let a : ℝ := 1 / ((G.minDegree : ℝ) + 1 / 2)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hprod : a * ((G.minDegree : ℝ) + 1 / 2) = 1 := by
      exact one_div_mul_cancel (ne_of_gt (by positivity))
    have hf (x : V) : (f.val x : ℝ) ≤ a := by
      have hx : (f.val x : ℝ) ≤ 1 / ((G.degree x : ℝ) + 1 / 2) := by
        calc
          (f.val x : ℝ) ≤ ((1 / ((G.degree x : ℚ) + 1 / 2) : ℚ) : ℝ) :=
            Rat.cast_le.mpr (h.admissible.1 x)
          _ = _ := by push_cast; rfl
      exact hx.trans (one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.mpr (G.minDegree_le_degree x)) le_rfl))

    -- Count the surviving neighbors together with the known deleted neighbors.
    let N (x : V) := Finset.univ.filter (fun y : S ↦ G.Adj x y.val)
    let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
    have hcount (x : V) (D : Finset V) (hD : ∀ y ∈ D, y ∉ S ∧ G.Adj x y) :
        (N x).card + D.card ≤ G.degree x := by
      have hdis : Disjoint ((N x).map e) D := by
        refine Finset.disjoint_left.mpr ?_
        intro y hy hyD
        obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
        exact (hD _ hyD).1 z.property
      have hsub : (N x).map e ∪ D ⊆ G.neighborFinset x := by
        intro y hy
        rw [G.mem_neighborFinset]
        rcases Finset.mem_union.mp hy with hy | hy
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
          exact (Finset.mem_filter.mp hz).2
        · exact (hD y hy).2
      simpa only [Finset.card_union_of_disjoint hdis, Finset.card_map, G.card_neighborFinset_eq_degree]
        using Finset.card_le_card hsub
    have hc0 : (N u).card + 1 ≤ G.minDegree := by
      simpa [hdu] using hcount u {v} (by
        intro y hy
        rw [Finset.mem_singleton] at hy
        subst y
        exact ⟨by simp [S], hvu.symm⟩)
    have hc1 : (N v).card + 2 ≤ G.minDegree := by
      simpa [hv, Finset.card_insert_of_notMem (show u ∉ ({w} : Finset V) by simpa using huw)] using
        hcount v {u, w} (by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact ⟨by simp [S], hvu⟩
          rw [Finset.mem_singleton] at hy
          subst y
          exact ⟨by simp [S], hvw⟩)
    have hc2 : (N w).card + 1 ≤ G.minDegree := by
      simpa [hdw] using hcount w {v} (by
        intro y hy
        rw [Finset.mem_singleton] at hy
        subst y
        exact ⟨by simp [S], hvw.symm⟩)
    have hlist (x : V) (k : ℕ) (hc : (N x).card + k ≤ G.minDegree) :
        0.5 * a + (k : ℝ) * a ≤ MeasureTheory.volume.real (AvailablePalette ψ x) := by
      have hsum : (N x).sum (fun y ↦ MeasureTheory.volume.real (ψ.colors y)) ≤ (N x).card * a := by
        simpa only [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul (N x) _ a (fun y _ ↦ ((hψ y).2).le.trans (hf y.val))
      have hcR : ((N x).card : ℝ) + (k : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hc
      have hmul := mul_le_mul_of_nonneg_right hcR ha
      have hbound := (AvailablePaletteMeasure ψ x).2
      change 1 - (N x).sum (fun y ↦ MeasureTheory.volume.real (ψ.colors y)) ≤ _ at hbound
      nlinarith only [hmul, hsum, hprod, hbound]

    let q : Fin 3 → V := ![u, v, w]
    let L (i : Fin 3) := AvailablePalette ψ (q i)
    have hunit (i : Fin 3) : L i ⊆ Set.Icc 0 1 := fun _ hy ↦ hy.1
    obtain ⟨P, hp01, hp12, hP⟩ := ThreeVertexListExtension L
      (fun i ↦ (AvailablePaletteMeasure ψ (q i)).1) hunit a ha
      (by change _ ≤ MeasureTheory.volume.real (AvailablePalette ψ u); linarith only [hlist u 1 hc0])
      (by change _ ≤ MeasureTheory.volume.real (AvailablePalette ψ v); linarith only [hlist v 2 hc1])
      (by change _ ≤ MeasureTheory.volume.real (AvailablePalette ψ w); linarith only [hlist w 1 hc2])
    have hindex (x : (Sᶜ : Set V)) : ∃ i : Fin 3, q i = x.val := by
      have hx : x.val = u ∨ x.val = v ∨ x.val = w := by
        by_contra hnot
        exact x.property hnot
      rcases hx with hx | hx | hx
      · exact ⟨0, hx.symm⟩
      · exact ⟨1, hx.symm⟩
      · exact ⟨2, hx.symm⟩
    choose idx hidx using hindex
    have hpath (i j : Fin 3) (hij : G.Adj (q i) (q j)) : Disjoint (P i) (P j) := by
      fin_cases i <;> fin_cases j <;>
        first | exact hp01 | exact hp01.symm | exact hp12 | exact hp12.symm
              | exact (hij.ne rfl).elim | exact (hnuw hij).elim | exact (hnuw hij.symm).elim
    let χ : FractionalColoring (G.induce Sᶜ) :=
      { colors := fun x ↦ P (idx x)
        in_unit := fun x ↦ (hP (idx x)).1.trans (hunit (idx x))
        measurable := fun x ↦ (hP (idx x)).2.1
        adj_disjoint := by
          intro x y hxy
          apply hpath
          rw [hidx x, hidx y]
          exact hxy }
    obtain ⟨θ, hS, hcomp⟩ := GlueFractionalColoring ψ χ (by
      intro x
      change P (idx x) ⊆ AvailablePalette ψ x.val
      rw [← hidx x]
      exact (hP (idx x)).1)
    refine ⟨θ, fun x ↦ ?_⟩
    by_cases hx : x ∈ S
    · rw [hS ⟨x, hx⟩, (hψ ⟨x, hx⟩).2]
    · rw [hcomp ⟨x, hx⟩]
      change (f.val x : ℝ) ≤ MeasureTheory.volume.real (P (idx ⟨x, hx⟩))
      rw [(hP _).2.2]
      exact hf x

  have hcontain (T : Finset V) (hc : G.IsClique (T : Set V))
      (hd : ∀ x ∈ T, G.degree x = G.minDegree) (hvT : v ∈ T) : T ⊆ K := by
    intro x hx
    apply (hmem x).mpr
    by_cases he : x = v
    · exact Or.inl he
    · exact Or.inr ⟨hc hvT hx (Ne.symm he), hd x hx⟩
  have hvK : v ∈ K := (hmem v).mpr (Or.inl rfl)
  exact ⟨⟨⟨v, hvK⟩, hclique, hdeg, fun T hKT hc hd ↦
      Finset.Subset.antisymm (hcontain T hc hd (hKT hvK)) hKT⟩,
    fun T hT hvT ↦ (hT.maximal K (hcontain T hT.clique hT.degree_eq hvT) hclique hdeg).symm⟩
