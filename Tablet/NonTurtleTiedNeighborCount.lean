import Tablet.Turtle

open scoped Classical

-- [TABLET NODE: NonTurtleTiedNeighborCount]
theorem NonTurtleTiedNeighborCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P)
    {v u w : V} {X : Finset V} (he : EssentialCycleRestriction G P v u w X)
    (hn : ¬ Turtle G f P) (hδ : G.minDegree = 2) (hm : X.card = 2)
    (h0 : (P 0).card = 1) (hu : G.degree u = 4) (hw : G.degree w = 4)
    {x y : V} (hxy : (x = u ∧ y = w) ∨ (x = w ∧ y = u))
    (htie : ((G.neighborFinset x).filter (fun z ↦ G.degree z = 2)).card ≤
      ((G.neighborFinset y).filter (fun z ↦ G.degree z = 2)).card) :
    ((G.neighborFinset x).filter (fun z ↦ G.degree z = 2)).card ≤ 1 := by
-- BODY
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h0
  have pv : p ∈ P 0 := by simp [hp]
  have vv : v ∈ P 1 := by simp [he.part_one]
  have uu : u ∈ P 4 := by simp [he.part_four]
  have apart {i j : Fin 5} (ij : i ≠ j) {a b : V} (ha : a ∈ P i) (hb : b ∈ P j) :
      a ≠ b := fun e ↦ Finset.disjoint_left.mp (hP.disjoint ij) (e ▸ ha) hb
  have edge (i : Fin 5) {a b : V} (ha : a ∈ P i) (hb : b ∈ P (i+1)) : G.Adj a b :=
    hP.consecutive i (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb)
      (apart (by fin_cases i <;> decide) ha hb)
  have epv := edge 0 pv vv
  have evw := edge 1 vv he.part_two
  have eup := edge 4 uu pv
  have pw := apart (by decide) pv he.part_two
  have vu := apart (by decide) vv uu
  have uw := apart (by decide) uu he.part_two
  have full (z a b : V) (hz : G.degree z = 2) (hab : a ≠ b) (ha : G.Adj z a)
      (hb : G.Adj z b) : G.neighborFinset z = {a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (G.mem_neighborFinset _ _).mpr ha
      · exact Finset.mem_singleton.mp ht ▸ (G.mem_neighborFinset _ _).mpr hb
    · simp [G.card_neighborFinset_eq_degree, hz, hab]
  have Nv := full v p w ((hP.min_vertices v (Finset.mem_union_right _ vv)).trans hδ)
    pw epv.symm evw
  have Np := full p v u ((hP.min_vertices p (Finset.mem_union_left _ pv)).trans hδ)
    vu epv eup.symm
  have uv : ¬ G.Adj u v := by
    intro adj
    have z := (G.mem_neighborFinset _ _).mpr adj.symm
    rw [Nv] at z
    simp [apart (by decide) uu pv, uw] at z
  have wp : ¬ G.Adj w p := by
    intro adj
    have z := (G.mem_neighborFinset _ _).mpr adj.symm
    rw [Np] at z
    simp [apart (by decide) he.part_two vv, uw.symm] at z
  let L (t : V) := (G.neighborFinset t).filter (fun z ↦ G.degree z = 2)
  have outside (t : V) (et : t = u ∨ t = w) (many : 1 < (L t).card) :
      ∃ z ∉ P 0 ∪ P 1, G.Adj t z ∧ G.degree z = 2 := by
    by_contra! no
    have inside {z : V} (hz : z ∈ L t) : z = p ∨ z = v := by
      obtain ⟨hadj, hd⟩ := Finset.mem_filter.mp hz
      have mem : z ∈ P 0 ∪ P 1 := by
        by_contra hn
        exact no z hn ((G.mem_neighborFinset _ _).mp hadj) hd
      simpa [hp, he.part_one] using mem
    have small (a : V) (sub : L t ⊆ {a}) : False := by
      have sz := Finset.card_le_card sub
      rw [Finset.card_singleton] at sz
      omega
    rcases et with rfl | rfl
    · apply small p
      intro z hz
      exact Finset.mem_singleton.mpr ((inside hz).resolve_right (fun e ↦
        uv (e ▸ (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz).1)))
    · apply small v
      intro z hz
      exact Finset.mem_singleton.mpr ((inside hz).resolve_left (fun e ↦
        wp (e ▸ (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz).1)))
  by_contra! many
  apply hn
  refine ⟨hP,hδ,v,u,w,X,he,hm,hu,hw,?_⟩
  intro t ht
  have et : t = u ∨ t = w := by simpa using ht
  apply outside t et
  change (L x).card ≤ (L y).card at htie
  change 1 < (L x).card at many
  rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases et with rfl | rfl <;>
    first | exact many | exact many.trans_le htie
