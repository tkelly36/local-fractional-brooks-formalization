import Tablet.CycleCommonPalette
import Tablet.CyclePartTwoList
import Tablet.FirstCycleEndpointList
import Tablet.SecondCycleEndpointList
import Tablet.SinkCliqueOverlap
import Tablet.SkewTurtle
import Tablet.ReservedMinimumCliqueExtension
import Tablet.CycleLowPartCompletion
import Tablet.CycleSinkNeighborhood
import Tablet.ReservedIndependentExtension

open scoped Classical

-- [TABLET NODE: DangerousCycleClassification]
theorem DangerousCycleClassification {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) :
    2 * (P 0).card = G.minDegree ∧ 2 * (P 2).card = G.minDegree ∧
    (G.minDegree = 2 → Turtle G f P ∨ SkewTurtle G f P) := by
-- BODY
  classical
  let T := P 2 ∪ P 3 ∪ P 4
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hP.singleton_one
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hP.singleton_four
  have hu4 : u ∈ P 4 := by simp [hu]
  have one4 {b : V} (hb : b ∈ P 4) : b = u := by simpa [hu] using hb
  obtain ⟨w, hw, nadj⟩ : ∃ w ∈ P 2, ¬ G.Adj u w := by
    as_aux_lemma =>
      by_contra! allAdj
      have across {a b : V} (ha : a ∈ P 2 ∪ P 3) (hb : b ∈ P 4) (ab : a ≠ b) : G.Adj a b := by
        rcases Finset.mem_union.mp ha with ha | ha
        · rw [one4 hb]; exact (allAdj a ha).symm
        · exact hP.consecutive 3 (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hb) ab
      have cl : G.IsClique (T : Set V) := by
        intro a ha b hb ne
        rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
        · exact hP.consecutive 2 ha hb ne
        · exact across ha hb ne
        · exact (across hb ha ne.symm).symm
        · exact (ne ((one4 ha).trans (one4 hb).symm)).elim
      exact (not_lt_of_ge (h.admissible.2 T cl)) hP.overweight
  let X := T.filter (fun a ↦ G.degree a = T.card - 1)
  have he : EssentialCycleRestriction G P v u w X := ⟨hv, hu, hw, nadj, rfl⟩
  have low {a : V} (ha : a ∈ X) : a ∈ T ∧ G.degree a = T.card - 1 := Finset.mem_filter.mp ha
  have nePart {i j : Fin 5} (ij : i ≠ j) {a b : V} (ha : a ∈ P i) (hb : b ∈ P j) : a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp (hP.disjoint ij) ha hb
  have uw := nePart (by decide : (4 : Fin 5) ≠ 2) hu4 hw
  obtain ⟨lower, _, half, sum02, capU, capW, _, _, emptySizes⟩ := EssentialCycleBounds h hP he
  change G.minDegree + 1 ≤ T.card at lower
  change T.card ≤ 2 * X.card at half
  by_cases dis : Disjoint X (P 3)
  · obtain ⟨s0, s2⟩ := emptySizes dis
    refine ⟨s0, s2, fun d2 ↦ Or.inr ⟨hP, d2, v, u, w, X, he, ?_⟩⟩
    have sz : (P 2).card = 1 := by omega
    have pair : X ⊆ {u, w} := by
      intro a ha
      rcases Finset.mem_union.mp (low ha).1 with h23 | h4
      · rcases Finset.mem_union.mp h23 with h2 | h3
        · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp sz
          have eq := (Finset.mem_singleton.mp (hb ▸ h2)).trans (Finset.mem_singleton.mp (hb ▸ hw)).symm
          simp [eq]
        · exact (Finset.disjoint_left.mp dis ha h3).elim
      · simp [one4 h4]
    have cardPair : ({u,w} : Finset V).card = 2 := by simp [uw]
    have eqX : X = {u,w} := Finset.eq_of_subset_of_card_le pair (by omega)
    have cu := (low (a := u) (by rw [eqX]; simp)).2
    have cw := (low (a := w) (by rw [eqX]; simp)).2
    have hi := hP.higher_vertices u (Finset.mem_union_right _ hu4)
    rw [eqX, cardPair] at half ⊢
    exact ⟨rfl, by omega, by omega⟩
  have h3 : (X ∩ P 3).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp dis
  have pos2 : 0 < (P 2).card := Finset.card_pos.mpr ⟨w, hw⟩
  by_cases turtle : Turtle G f P
  · have d2 := turtle.min_degree
    have size := hP.size_two
    exact ⟨by omega, by omega, fun _ ↦ Or.inl turtle⟩
  let J := P 0 ∪ P 1
  have hJ (a : V) (ha : a ∈ T) : a ∉ J := by
    intro hj
    have apart {i j : Fin 5} (ij : i ≠ j) : a ∈ P i → a ∈ P j → False :=
      fun hi hj ↦ Finset.disjoint_left.mp (hP.disjoint ij) hi hj
    rcases Finset.mem_union.mp hj with hj | hj <;> rcases Finset.mem_union.mp ha with ha | ha4
    · exact (Finset.mem_union.mp ha).elim (apart (by decide : (0 : Fin 5) ≠ 2) hj)
        (apart (by decide : (0 : Fin 5) ≠ 3) hj)
    · exact apart (by decide : (0 : Fin 5) ≠ 4) hj ha4
    · exact (Finset.mem_union.mp ha).elim (apart (by decide : (1 : Fin 5) ≠ 2) hj)
        (apart (by decide : (1 : Fin 5) ≠ 3) hj)
    · exact apart (by decide : (1 : Fin 5) ≠ 4) hj ha4
  let k (a : V) := ((G.neighborFinset a).filter (fun b ↦ G.degree b = G.minDegree)).card
  obtain ⟨x, y, order, which⟩ : ∃ x y : V, ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) ∧
      ((x = w ∧ w ∈ X) ∨ (x = u ∧ u ∈ X ∧ w ∉ X) ∨
       (u ∉ X ∧ w ∉ X ∧ ((2 ≤ (P 2).card ∧ x = w) ∨
       ((P 2).card = 1 ∧ G.degree x ≤ G.degree y ∧ (G.degree x = G.degree y → k x ≤ k y))))) := by
    as_aux_lemma =>
      clear * - pos2
      by_cases hwX : w ∈ X
      · exact ⟨w, u, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, hwX⟩⟩
      by_cases huX : u ∈ X
      · exact ⟨u, w, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, huX, hwX⟩)⟩
      by_cases sz : 2 ≤ (P 2).card
      · exact ⟨w, u, Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨huX, hwX, Or.inl ⟨sz, rfl⟩⟩)⟩
      have sz1 : (P 2).card = 1 := by omega
      by_cases first : G.degree u ≤ G.degree w ∧ (G.degree u = G.degree w → k u ≤ k w)
      · exact ⟨u, w, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨huX, hwX, Or.inr ⟨sz1, first⟩⟩)⟩
      · exact ⟨w, u, Or.inr ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨huX, hwX, Or.inr
          ⟨sz1, by omega, by intro _; by_contra! hn; exact first ⟨by omega, fun _ ↦ by omega⟩⟩⟩)⟩
  have xy : x ≠ y := order.elim (fun ⟨ex,ey⟩ ↦ ex ▸ ey ▸ uw) (fun ⟨ex,ey⟩ ↦ ex ▸ ey ▸ uw.symm)
  have nonedge : ¬ G.Adj x y := by
    rcases order with ⟨ex,ey⟩ | ⟨ex,ey⟩ <;> rw [ex, ey]
    · exact nadj
    · exact fun e ↦ nadj e.symm
  have perm (a : V) : (a = x ∨ a = y) ↔ (a = u ∨ a = w) := by
    rcases order with ⟨ex,ey⟩ | ⟨ex,ey⟩ <;> rw [ex,ey]
    exact or_comm
  have xu := (perm x).mp (Or.inl rfl)
  have yu := (perm y).mp (Or.inr rfl)
  have inT {a : V} (ha : a = u ∨ a = w) : a ∈ T := ha.elim
    (fun e ↦ e ▸ Finset.mem_union_right _ hu4)
    (fun e ↦ e ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hw))
  have not3 {a : V} (ha : a = u ∨ a = w) : a ∉ P 3 := by
    intro mem
    rcases ha with rfl | rfl
    · exact nePart (by decide : (4 : Fin 5) ≠ 3) hu4 mem rfl
    · exact nePart (by decide : (2 : Fin 5) ≠ 3) hw mem rfl
  let S₀ := (↑(P 0 ∪ X ∪ {v, u, w}) : Set V)ᶜ
  have s₀ (a : V) : a ∈ S₀ ↔ a ∉ J ∧ a ∉ X ∧ a ≠ x ∧ a ≠ y := by
    simp only [S₀, J, hv, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    have pp := perm a
    clear * - pp
    tauto
  let d : ℝ := G.minDegree + 1/2
  let m := max ((G.degree u : ℝ) + G.degree w - T.card + 1/2) d
  let c : ℝ := (1/2) / m
  have dp : 0 < d := by dsimp [d]; positivity
  have dm : d ≤ m := le_max_right _ _
  have mp := dp.trans_le dm
  have small : c ≤ (1/2) / d := div_le_div_of_nonneg_left (by norm_num) dp dm
  obtain ⟨φ, hφ, mass⟩ := CycleCommonPalette h hP he
  obtain ⟨_, _, C, _, Csub, Cm, Cmass⟩ := ExactPaletteSubset
    ((AvailablePaletteMeasure φ u).1.inter (AvailablePaletteMeasure φ w).1)
    (Set.inter_subset_left.trans Set.sdiff_subset) (show 0 ≤ c by dsimp only [c]; positivity) mass
  have forEnd {a : V} (ha : a = u ∨ a = w) : C ⊆ AvailablePalette φ a := by
    rcases ha with e | e <;> rw [e]
    · exact Csub.trans Set.inter_subset_left
    · exact Csub.trans Set.inter_subset_right
  have fits {a : V} (ha : a = u ∨ a = w) : MeasureTheory.volume.real C ≤ (f.val a : ℝ) := by
    have cap : G.degree a ≤ 2 * G.minDegree := ha.elim (fun e ↦ e ▸ capU) (fun e ↦ e ▸ capW)
    have capR : (G.degree a : ℝ) ≤ 2 * G.minDegree := by exact_mod_cast cap
    rw [Cmass, ht]; push_cast
    apply small.trans
    apply (div_le_div_iff₀ dp (by positivity)).mpr
    dsimp only [d]; linarith only [capR]
  have yout : y ∉ S₀ := fun hy ↦ ((s₀ y).mp hy).2.2.2 rfl
  obtain ⟨φ₁, exact₁, old₁, reserve₁⟩ := ReservedIndependentExtension φ hφ {y}
    (Set.disjoint_singleton_left.mpr yout) (Set.pairwise_singleton _ _) Cm
    (fun a (ha : a = y) ↦ ha ▸ ⟨forEnd yu, fits yu, FirstCycleEndpointList h ht hP he φ hφ yu⟩)
  have Cy := reserve₁ ⟨y, rfl⟩
  let S₁ := insert y S₀
  have s₁ (a : V) : a ∈ S₁ ↔ a = y ∨ a ∈ S₀ := Set.mem_insert_iff
  have Jout (a : V) (ha : a ∈ J) : a ∉ S₁ := by
    rintro (rfl | mem)
    · exact hJ _ (inT yu) ha
    · exact ((s₀ _).mp mem).1 ha
  have xout : x ∉ S₁ := fun mem ↦ ((s₁ x).mp mem).elim xy (fun hh ↦ ((s₀ _).mp hh).2.2.1 rfl)
  obtain ⟨z, hz, zx⟩ : ∃ z ∈ J, G.Adj z x := by
    rcases xu with rfl | rfl
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (pos2.trans_le hP.size_two)
      exact ⟨z, Finset.mem_union_left _ hz, hP.consecutive 4 (Finset.mem_union_right _ hz)
        (Finset.mem_union_left _ hu4) (nePart (by decide : (0 : Fin 5) ≠ 4) hz hu4)⟩
    · have v1 : v ∈ P 1 := by simp [hv]
      exact ⟨v, Finset.mem_union_right _ v1, hP.consecutive 1 (Finset.mem_union_left _ v1)
        (Finset.mem_union_right _ hw) (nePart (by decide : (1 : Fin 5) ≠ 2) v1 hw)⟩
  obtain ⟨φ₂, exact₂, old₂, avoid⟩ := ReservedMinimumCliqueExtension ht φ₁ exact₁ J
    (hP.consecutive 0) hP.min_vertices Jout xout (hJ _ (inT xu)) hz zx Cm
    ((forEnd xu).trans Set.sdiff_subset) (Cmass ▸ small)
  let S₂ := S₁ ∪ (J : Set V)
  have s₂ (a : V) : a ∈ S₂ ↔ a = y ∨ (a ∉ X ∧ a ≠ x) := by
    change (a ∈ S₁ ∨ a ∈ J) ↔ _
    rw [s₁, s₀]
    have jx : a ∈ J → a ≠ x := fun hj eq ↦ hJ _ (inT xu) (eq ▸ hj)
    have jX : a ∈ J → a ∉ X := fun hj hx ↦ hJ _ (low hx).1 hj
    clear * - jx jX
    tauto
  have Cx : C ⊆ AvailablePalette φ₂ x := by
    intro t htC
    have before := forEnd xu htC
    refine ⟨before.1, ?_⟩
    intro hin
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hin
    obtain ⟨adj, color⟩ := Set.mem_iUnion.mp hb
    rcases b.property with b₁ | bJ
    · rw [old₂ ⟨b.val, b₁⟩] at color
      rcases (s₁ _).mp b₁ with eq | b₀
      · exact nonedge (eq ▸ adj)
      · rw [old₁ ⟨b.val, b₀⟩] at color
        exact before.2 (Set.mem_iUnion.mpr ⟨⟨b.val, b₀⟩, Set.mem_iUnion.mpr ⟨adj, color⟩⟩)
    · exact Set.disjoint_left.mp (avoid ⟨b.val, bJ⟩) color htC
  have y₂ : y ∈ S₂ := (s₂ y).mpr (Or.inl rfl)
  have Cy₂ : C ⊆ φ₂.colors ⟨y, y₂⟩ := by
    rw [old₂ ⟨y, Set.mem_insert _ _⟩]; exact Cy
  have x₂ : x ∉ S₂ := fun hx ↦ ((s₂ _).mp hx).elim xy (fun hh ↦ hh.2 rfl)
  have B₂ {a : V} (ha : a ∈ S₂) : a ∉ X ∩ P 3 := by
    intro hh
    obtain ⟨aX, a3⟩ := Finset.mem_inter.mp hh
    exact ((s₂ _).mp ha).elim (fun eq ↦ not3 yu (eq ▸ a3)) (fun hh ↦ hh.1 aX)
  have list₂ : (f.val x : ℝ) ≤ MeasureTheory.volume.real (AvailablePalette φ₂ x) := by
    as_aux_lemma =>
      rcases which with ⟨xw, wX⟩ | rest
      · have hx : x ∈ P 2 ∩ X := xw ▸ Finset.mem_inter.mpr ⟨hw, wX⟩
        exact CyclePartTwoList h ht hP he h3 hx (Set.disjoint_left.mpr fun a ha hin ↦
          (Finset.mem_insert.mp hin).elim (fun eq ↦ x₂ (eq ▸ ha)) (B₂ ha)) φ₂ exact₂
      · have yn : y ∉ X := by
          rcases rest with ⟨eq, _, out⟩ | ⟨uout, wout, _⟩
          · rcases yu with ey | ey
            · exact (xy (eq.trans ey.symm)).elim
            · exact ey ▸ out
          · exact yu.elim (fun e ↦ e ▸ uout) (fun e ↦ e ▸ wout)
        have dom : S₂ = (↑(insert x X) : Set V)ᶜ := by
          ext a
          rw [s₂]
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert]
          constructor
          · rintro (rfl | hh)
            · exact not_or.mpr ⟨xy.symm, yn⟩
            · exact not_or.mpr ⟨hh.2, hh.1⟩
          · intro hh; exact Or.inr ⟨fun hx ↦ hh (Or.inr hx), fun eq ↦ hh (Or.inl eq)⟩
        have applyOn {D : Set V} (eq : D = (↑(insert x X) : Set V)ᶜ)
            (θ : FractionalColoring (G.induce D)) (ex : ∀ a, MeasureTheory.volume.real (θ.colors a) = (f.val a.val : ℝ)) :
            (f.val x : ℝ) ≤ MeasureTheory.volume.real (AvailablePalette θ x) := by
          subst D
          exact SecondCycleEndpointList h ht hP he turtle order rest θ ex
        exact applyOn dom φ₂ exact₂
  obtain ⟨φ₃, exact₃, old₃, reserve₃⟩ := ReservedIndependentExtension φ₂ exact₂ {x}
    (Set.disjoint_singleton_left.mpr x₂) (Set.pairwise_singleton _ _) Cm
    (fun a (ha : a = x) ↦ ha ▸ ⟨Cx, fits xu, list₂⟩)
  have Cx₃ := reserve₃ ⟨x, rfl⟩
  let S₃ := insert x S₂
  have sub₃ : S₃ ⊆ (↑(X ∩ P 3) : Set V)ᶜ := by
    rintro a (rfl | ha)
    · exact fun mem ↦ not3 xu (Finset.mem_inter.mp mem).2
    · exact B₂ ha
  have missing (a : V) (ha : a ∉ S₃) (hb : a ∉ X ∩ P 3) : a ∈ P 2 ∩ X := by
    have ax : a ≠ x := fun e ↦ ha (Or.inl e)
    have ay : a ≠ y := fun e ↦ ha (Or.inr ((s₂ _).mpr (Or.inl e)))
    have aX : a ∈ X := by by_contra hn; exact ha (Or.inr ((s₂ _).mpr (Or.inr ⟨hn, ax⟩)))
    refine Finset.mem_inter.mpr ⟨?_, aX⟩
    rcases Finset.mem_union.mp (low aX).1 with h23 | h4
    · exact (Finset.mem_union.mp h23).resolve_right (fun h3 ↦ hb (Finset.mem_inter.mpr ⟨aX, h3⟩))
    · exact (((perm a).mpr (Or.inl (one4 h4))).elim ax ay).elim
  obtain ⟨ψ, exactψ, oldψ⟩ := CycleLowPartCompletion h ht hP he h3 sub₃ missing φ₃ exact₃
  have y₃ : y ∈ S₃ := Or.inr y₂
  have Cy₃ : C ⊆ φ₃.colors ⟨y, y₃⟩ := by rw [old₃ ⟨y, y₂⟩]; exact Cy₂
  have endC (a : V) (ha : a = u ∨ a = w) :
      ∃ hb : a ∉ X ∩ P 3, C ⊆ ψ.colors ⟨a, hb⟩ := by
    rcases (perm a).mpr ha with ea | ea <;> subst a
    · refine ⟨sub₃ (Set.mem_insert _ _), ?_⟩
      rw [oldψ ⟨x, Set.mem_insert _ _⟩]; exact Cx₃
    · refine ⟨sub₃ y₃, ?_⟩
      rw [oldψ ⟨y, y₃⟩]; exact Cy₃
  obtain ⟨uB, Cu⟩ := endC u (Or.inl rfl)
  obtain ⟨wB, Cw⟩ := endC w (Or.inr rfl)
  let K := X ∩ P 3
  have sink := CycleSinkNeighborhood hP he
  have edge {a b : V} (ha : a ∈ K) (hb : b ∈ T) (ne : a ≠ b) : G.Adj a b := by
    apply (G.mem_neighborFinset _ _).mp
    rw [(sink a ha).1]
    exact Finset.mem_erase.mpr ⟨ne.symm, hb⟩
  have ck : G.IsClique (K : Set V) := fun _ ha _ hb ne ↦
    edge ha (low (Finset.mem_inter.mp hb).1).1 ne
  have adjU (a : V) (ha : a ∈ K) : G.Adj u a :=
    (edge ha (inT (Or.inl rfl)) (fun e ↦ uB (e ▸ ha))).symm
  have adjW (a : V) (ha : a ∈ K) : G.Adj w a :=
    (edge ha (inT (Or.inr rfl)) (fun e ↦ wB (e ▸ ha))).symm
  let D := (K : Set V)ᶜ
  let S := (↑(insert u (insert w K)) : Set V)ᶜ
  let old (a : S) : D :=
    ⟨a.val, fun ha ↦ a.property (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))⟩
  let φ₄ : FractionalColoring (G.induce S) :=
    { colors := fun a ↦ ψ.colors (old a)
      in_unit := fun a ↦ ψ.in_unit (old a)
      measurable := fun a ↦ ψ.measurable (old a)
      adj_disjoint := fun {a b} ab ↦ ψ.adj_disjoint (u := old a) (v := old b) ab }
  have inheritList (e : D) : ψ.colors e ⊆ AvailablePalette φ₄ e.val := by
    intro p hp
    refine ⟨ψ.in_unit e hp, ?_⟩
    intro hin
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hin
    obtain ⟨adj, hb⟩ := Set.mem_iUnion.mp hb
    exact Set.disjoint_left.mp (ψ.adj_disjoint (u := e) (v := old b) adj) hp hb
  have finiteMass {A : Set ℝ} (ha : A ⊆ Set.Icc 0 1) : MeasureTheory.volume A ≠ ⊤ :=
    MeasureTheory.measure_ne_top_of_subset ha (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have listMass (e : D) : (f.val e.val : ℝ) ≤ MeasureTheory.volume.real (AvailablePalette φ₄ e.val) := by
    rw [← exactψ e]
    exact MeasureTheory.measureReal_mono (inheritList e) (finiteMass Set.sdiff_subset)
  have bound := SinkCliqueOverlap h ht K ck (T.card - 1)
    (fun _ ha ↦ (low (Finset.mem_inter.mp ha).1).2)
    (fun a ha b ab _ ↦ (sink a ha).2 b ab) u w uw nadj adjU adjW φ₄
    (fun a ↦ exactψ (old a)) (listMass ⟨u, uB⟩) (listMass ⟨w, wB⟩)
  have hT : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, inT (Or.inl rfl)⟩
  rw [Nat.cast_sub hT, Nat.cast_one] at bound
  have eq : (G.degree u : ℝ) + G.degree w - (T.card - 1 : ℝ) - 1/2 =
      G.degree u + G.degree w - (T.card : ℝ) + 1/2 := by ring
  rw [eq] at bound
  have common := Set.subset_inter (Cu.trans (inheritList ⟨u, uB⟩)) (Cw.trans (inheritList ⟨w, wB⟩))
  have le := MeasureTheory.measureReal_mono common (finiteMass (Set.inter_subset_left.trans Set.sdiff_subset))
  exact (not_lt_of_ge Cmass.ge (le.trans_lt bound)).elim
