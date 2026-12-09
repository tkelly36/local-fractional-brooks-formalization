import Tablet.BaseCliqueOutsidePositive
import Tablet.DangerousCycleClassification
import Tablet.ExtractDangerousCycleBlowup
import Tablet.GlueColoringsOnClique
import Tablet.SkewTurtleBoundary

open scoped Classical

-- [TABLET NODE: DegreeTwoInTurtle]
theorem DegreeTwoInTurtle {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {v : V} (hv : G.degree v = 2) :
    ∃ P : Fin 5 → Finset V, Turtle G f P ∧ v ∈ P 0 ∪ P 1 := by
-- BODY
  classical
  have delta : G.minDegree = 2 :=
    le_antisymm (hv ▸ G.minDegree_le_degree v) (NoSimplicialVertex h).2.1
  let K := insert v ((G.neighborFinset v).filter fun x ↦ G.degree x = G.minDegree)
  have hK : BaseClique G K := (BaseCliqueThroughVertex h (hv.trans delta.symm)).1
  have vK : v ∈ K := Finset.mem_insert_self _ _
  let A := (BaseCliqueNeighbors G K).1
  let U := (BaseCliqueNeighbors G K).2
  let ell := G.minDegree + 1 - K.card - A.card
  have large := (BaseCliqueSize h hK).2
  have pos : 0 < ell := BaseCliqueOutsidePositive h ht hK
  have inc := BaseCliqueIncidences hK
  have sumle : K.card + A.card ≤ G.minDegree + 1 := inc.1
  have ck : K.card = 2 := by dsimp only [ell] at pos; omega
  have ca : A.card = 0 := by dsimp only [ell] at pos; omega
  have ce : ell = 1 := by simp [ell, delta, ck, ca]
  have single (x : V) (hx : x ∈ K) :
      ∃ y, (U.filter fun z ↦ G.Adj x z) = {y} :=
    Finset.card_eq_one.mp ((inc.2.1 x hx).trans ce)
  obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne (show 1 < K.card by omega) v
  obtain ⟨u, hu⟩ := single a ha
  obtain ⟨w, hw⟩ := single v vK
  have hu' : u ∈ U.filter (fun z ↦ G.Adj a z) := hu ▸ Finset.mem_singleton_self _
  obtain ⟨uU, au⟩ := Finset.mem_filter.mp hu'
  let Q := K.filter fun z ↦ G.Adj u z
  have Qeq : Q = {a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨ha, au.symm⟩)
    · have bound : Q.card ≤ K.card - 1 := (inc.2.2.1 u uU).2
      simpa [ck] using bound
  have nonadj : ¬ G.Adj u v := by
    intro adj
    have mem : v ∈ Q := Finset.mem_filter.mpr ⟨vK, adj⟩
    rw [Qeq, Finset.mem_singleton] at mem
    exact hav mem.symm
  have enough : ell ≤ Q.card := by simp [ce, Qeq]
  obtain ⟨P, d, P0, P1, ne2, sub2, _⟩ :=
    ExtractDangerousCycleBlowup h ht hK vK nonadj uU enough
  change P 0 = Q at P0
  change P 2 ⊆ U.filter (fun z ↦ G.Adj v z) at sub2
  have P2 : P 2 = {w} := ne2.subset_singleton_iff.mp (hw ▸ sub2)
  have v1 : v ∈ P 1 := P1 ▸ Finset.mem_singleton_self _
  refine ⟨P, ?_, Finset.mem_union_right _ v1⟩
  rcases (DangerousCycleClassification h ht d).2.2 delta with turtle | skew
  · exact turtle
  exfalso
  let B := P 0 ∪ P 1 ∪ (P 2 ∪ P 3 ∪ P 4)
  obtain ⟨c3, boundary⟩ := SkewTurtleBoundary h skew
    (by simp [P0, Qeq]) (by simp [P2])
  change ∀ x ∈ B, (∃ y ∉ B, G.Adj x y) ↔ x ∈ P 3 at boundary
  have sub3 : P 3 ⊆ B := fun _ hx ↦
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  let S : Set V := ↑B
  let R : Set V := Sᶜ ∪ ↑(P 3)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (P 3).card by omega)
  obtain ⟨z, hz, _⟩ := (boundary p (sub3 hp)).2 hp
  have vS : v ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _ v1)
  have vR : v ∉ R := by
    rintro (out | h3)
    · exact out vS
    · exact Finset.disjoint_left.mp (d.disjoint (by decide : (1 : Fin 5) ≠ 3)) v1 h3
  have cover : S ∪ R = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  have overlap (x : V) (hx : x ∈ S ∩ R) : x ∈ P 3 := hx.2.resolve_left (fun hn ↦ hn hx.1)
  have clique : G.IsClique (S ∩ R) := by
    intro x hx y hy hne
    exact d.consecutive 3 (Finset.mem_union_left _ (overlap x hx))
      (Finset.mem_union_left _ (overlap y hy)) hne
  have sep : ∀ ⦃x y⦄, x ∈ S \ R → y ∈ R \ S → ¬ G.Adj x y := by
    intro x y hx hy adj
    exact hx.2 (Or.inr ((boundary x hx.1).1 ⟨y, hy.2, adj⟩))
  have exactOn (D : Set V) {x : V} (out : x ∉ D) :
      ∃ φ : FractionalColoring (G.induce D),
        ∀ t, MeasureTheory.volume.real (φ.colors t) = (f.val t.val : ℝ) := by
    let g : Demand D := ⟨fun t ↦ f.val t.val, fun t ↦ f.property t.val⟩
    have lt := Fintype.card_subtype_lt (p := fun t ↦ t ∈ D) out
    obtain ⟨φ, hφ⟩ := h.smaller lt (G.induce D) g (InducedAdmissibleBrooksDemand h.admissible D)
    obtain ⟨ψ, hψ⟩ := TrimFractionalColoring g φ hφ
    exact ⟨ψ, fun t ↦ (hψ t).2⟩
  obtain ⟨φ, hφ⟩ := exactOn S hz
  obtain ⟨ψ, hψ⟩ := exactOn R vR
  obtain ⟨χ, hχ⟩ := GlueColoringsOnClique f S R cover clique sep φ ψ hφ hψ
  exact h.uncolorable ⟨χ, fun x ↦ (hχ x).ge⟩
