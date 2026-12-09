import Tablet.DangerousCycleBlowup
import Tablet.BaseCliqueIncidences
import Tablet.BaseCliqueThroughVertex
import Tablet.ExtractionOverweightClique

open scoped Classical

-- [TABLET NODE: ExtractDangerousCycleBlowup]
theorem ExtractDangerousCycleBlowup {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f)
    (ht : ∀ v, f.val v = 1 / ((G.degree v : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K) {v u : V} (hv : v ∈ K) (hn : ¬ G.Adj u v) :
    let (A, U) := BaseCliqueNeighbors G K
    let ℓ := G.minDegree + 1 - K.card - A.card
    let Q := K.filter fun w ↦ G.Adj u w
    u ∈ U → ℓ ≤ Q.card →
    ∃ P : Fin 5 → Finset V, DangerousCycleBlowup G f P ∧ P 0 = Q ∧ P 1 = {v} ∧
      (P 2).Nonempty ∧ P 2 ⊆ U.filter (fun w ↦ G.Adj v w) ∧ P 4 = {u} := by
-- BODY
  classical
  let A := (BaseCliqueNeighbors G K).1
  let U := (BaseCliqueNeighbors G K).2
  let ℓ := G.minDegree + 1 - K.card - A.card
  let Q := K.filter (G.Adj u)
  let X := insert v Q
  let W := U.filter (G.Adj v)
  change u ∈ U → ℓ ≤ Q.card → ∃ P : Fin 5 → Finset V, DangerousCycleBlowup G f P ∧
    P 0 = Q ∧ P 1 = {v} ∧ (P 2).Nonempty ∧ P 2 ⊆ W ∧ P 4 = {u}
  intro hu hcount
  obtain ⟨R, hdis, heavy, pair⟩ := ExtractionOverweightClique h ht hK hv hn hu hcount
  change Disjoint R X at hdis
  change ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.Adj x y ∨ (x = u ∧ y ∈ W) ∨
    (y = u ∧ x ∈ W) at pair
  let V₂ := R ∩ W
  let V₃ := R \ insert u V₂
  have uW : u ∉ W := fun hw ↦ hn (Finset.mem_filter.mp hw).2.symm
  have obs : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! old
    exact heavy.not_ge (h.admissible.2 R old)
  obtain ⟨x, hx, y, hy, hxy, missing⟩ := obs
  have ends : u ∈ R ∧ V₂.Nonempty := by
    rcases (pair x hx y hy hxy).resolve_left missing with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
    · exact ⟨hx, y, Finset.mem_inter.mpr ⟨hy, hw⟩⟩
    · exact ⟨hy, x, Finset.mem_inter.mpr ⟨hx, hw⟩⟩
  have outside {b : V} (hb : b ∈ R) : b ∉ Q ∧ b ≠ v := by
    have hout := Finset.disjoint_left.mp hdis hb
    exact ⟨fun h ↦ hout (Finset.mem_insert_of_mem h), fun e ↦
      hout (Finset.mem_insert.mpr (Or.inl e))⟩
  have two {b : V} (hb : b ∈ V₂) : b ∈ R ∧ b ∈ W := Finset.mem_inter.mp hb
  have three {b : V} (hb : b ∈ V₃) : b ∈ R ∧ b ≠ u ∧ b ∉ V₂ := by
    simpa only [V₃, Finset.mem_sdiff, Finset.mem_insert, not_or] using hb
  have threeW {b : V} (hb : b ∈ V₃) : b ∉ W :=
    fun hw ↦ (three hb).2.2 (Finset.mem_inter.mpr ⟨(three hb).1, hw⟩)
  have twoU {b : V} (hb : b ∈ V₂) : b ≠ u := fun e ↦ uW (e ▸ (two hb).2)
  let P : Fin 5 → Finset V := ![Q, {v}, V₂, V₃, {u}]
  refine ⟨P, ?_, rfl, rfl, ends.2, (fun _ hb ↦ (two hb).2), rfl⟩
  have disj : Pairwise (fun i j ↦ Disjoint (P i) (P j)) := by
    as_aux_lemma =>
      let tag (b : V) : Fin 5 := if b ∈ Q then 0 else if b = v then 1 else
        if b ∈ V₂ then 2 else if b = u then 4 else 3
      have identifies (i : Fin 5) (b : V) (hb : b ∈ P i) : tag b = i := by
        fin_cases i
        · change b ∈ Q at hb
          simp [tag, hb]
        · change b ∈ ({v} : Finset V) at hb
          obtain rfl := Finset.mem_singleton.mp hb
          have hnQ : b ∉ Q := fun h ↦ hn (Finset.mem_filter.mp h).2
          simp [tag, hnQ]
        · change b ∈ V₂ at hb
          obtain ⟨hnq, hnv⟩ := outside (two hb).1
          simp [tag, hnq, hnv, hb]
        · change b ∈ V₃ at hb
          obtain ⟨hr, hnu, hn₂⟩ := three hb
          obtain ⟨hnq, hnv⟩ := outside hr
          simp [tag, hnq, hnv, hn₂, hnu]
        · change b ∈ ({u} : Finset V) at hb
          have eq := Finset.mem_singleton.mp hb
          subst b
          obtain ⟨hnq, hnv⟩ := outside ends.1
          have hn₂ : u ∉ V₂ := fun h ↦ uW (two h).2
          simp [tag, hnq, hnv, hn₂]
      exact fun i j hij ↦ Finset.disjoint_left.mpr fun b hi hj ↦
        hij ((identifies i b hi).symm.trans (identifies j b hj))
  have away {b c : V} (hb : b ∈ R) (hc : c ∈ R) (hbu : b ≠ u) (hcu : c ≠ u)
      (hne : b ≠ c) : G.Adj b c := (pair b hb c hc hne).resolve_right
    (fun hh ↦ hh.elim (fun hh ↦ hbu hh.1) (fun hh ↦ hcu hh.1))
  have offW {b c : V} (hb : b ∈ R) (hc : c ∈ R) (hbw : b ∉ W) (hcw : c ∉ W)
      (hne : b ≠ c) : G.Adj b c := (pair b hb c hc hne).resolve_right
    (fun hh ↦ hh.elim (fun hh ↦ hcw hh.2) (fun hh ↦ hbw hh.2))
  have first {b : V} (hb : b ∈ Q ∪ {v}) : b ∈ K := by
    rcases Finset.mem_union.mp hb with hq | hv'
    · exact (Finset.mem_filter.mp hq).1
    · exact (Finset.mem_singleton.mp hv') ▸ hv
  have cycles (i : Fin 5) : G.IsClique (↑(P i ∪ P (i + 1)) : Set V) := by
    as_aux_lemma =>
      fin_cases i
      · exact fun _ hb _ hc ↦ hK.clique (first hb) (first hc)
      · intro b hb c hc hne
        change b ∈ {v} ∪ V₂ at hb
        change c ∈ {v} ∪ V₂ at hc
        simp only [Finset.mem_union, Finset.mem_singleton] at hb hc
        rcases hb with rfl | hb <;> rcases hc with rfl | hc
        · exact (hne rfl).elim
        · exact (Finset.mem_filter.mp (two hc).2).2
        · exact (Finset.mem_filter.mp (two hb).2).2.symm
        · exact away (two hb).1 (two hc).1 (twoU hb) (twoU hc) hne
      · have member {b : V} (hb : b ∈ V₂ ∪ V₃) : b ∈ R ∧ b ≠ u :=
          (Finset.mem_union.mp hb).elim (fun h ↦ ⟨(two h).1, twoU h⟩)
            (fun h ↦ ⟨(three h).1, (three h).2.1⟩)
        exact fun _ hb _ hc ↦ away (member hb).1 (member hc).1 (member hb).2 (member hc).2
      · have member {b : V} (hb : b ∈ V₃ ∪ {u}) : b ∈ R ∧ b ∉ W := by
          rcases Finset.mem_union.mp hb with h | h
          · exact ⟨(three h).1, threeW h⟩
          · simpa only [Finset.mem_singleton.mp h] using And.intro ends.1 uW
        exact fun _ hb _ hc ↦ offW (member hb).1 (member hc).1 (member hb).2 (member hc).2
      · intro b hb c hc hne
        change b ∈ {u} ∪ Q at hb
        change c ∈ {u} ∪ Q at hc
        simp only [Finset.mem_union, Finset.mem_singleton] at hb hc
        rcases hb with rfl | hb <;> rcases hc with rfl | hc
        · exact (hne rfl).elim
        · exact (Finset.mem_filter.mp hc).2
        · exact (Finset.mem_filter.mp hb).2.symm
        · exact hK.clique (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hne
  have higher {b : V} (hb : b ∈ U) : G.minDegree + 1 ≤ G.degree b := by
    obtain ⟨hout, ⟨c, hc, ha⟩, _⟩ := (Finset.mem_filter.mp hb).2
    have ne : G.degree b ≠ G.minDegree := by
      intro he
      apply hout
      rw [(BaseCliqueThroughVertex h (hK.degree_eq c hc)).2 K hK hc]
      exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset ..).2 ha.symm, he⟩)
    have := G.minDegree_le_degree b
    omega
  have allR : V₂ ∪ V₃ ∪ {u} = R := by
    ext b
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ((h | h) | rfl)
      · exact (two h).1
      · exact (three h).1
      · exact ends.1
    · intro hr
      by_cases h₂ : b ∈ V₂
      · exact Or.inl (Or.inl h₂)
      by_cases he : b = u
      · exact Or.inr he
      exact Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨hr, by simp [he, h₂]⟩))
  refine ⟨disj, cycles, fun b hb ↦ hK.degree_eq _ (first hb), ?_, Finset.card_singleton _,
    Finset.card_singleton _, ?_, ?_⟩
  · intro b hb
    change b ∈ V₂ ∪ {u} at hb
    rcases Finset.mem_union.mp hb with hm | hm
    · exact higher (Finset.mem_filter.mp (two hm).2).1
    · exact higher ((Finset.mem_singleton.mp hm) ▸ hu)
  · have cardW : W.card = ℓ := (BaseCliqueIncidences hK).2.1 v hv
    exact (Finset.card_le_card (Finset.inter_subset_right : V₂ ⊆ W)).trans (cardW ▸ hcount)
  · change 1 < ∑ b ∈ V₂ ∪ V₃ ∪ {u}, f.val b
    rwa [allR]
