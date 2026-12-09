import Tablet.EssentialCycleBounds
import Tablet.SmallLowDegreePalette
import Tablet.AvailablePaletteMeasure
import Tablet.LargeLowDegreePalette
import Tablet.CycleBlowupInternalNeighbors
import Tablet.NoSimplicialVertex

open MeasureTheory
open scoped Classical

-- [TABLET NODE: FirstCycleEndpointList]
theorem FirstCycleEndpointList {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X)
    (φ : FractionalColoring (G.induce (↑(P 0 ∪ X ∪ {v, u, w}) : Set V)ᶜ))
    (hφ : ∀ x, volume.real (φ.colors x) = (f.val x.val : ℝ))
    {x : V} (hx : x = u ∨ x = w) :
    (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x) := by
-- BODY
  classical
  let T := P 2 ∪ P 3 ∪ P 4
  let B := P 0 ∪ P 1 ∪ T
  let S : Set V := (↑(P 0 ∪ X ∪ {v, u, w}) : Set V)ᶜ
  let N := Finset.univ.filter (fun y : S ↦ G.Adj x y.val)
  let emb := Function.Embedding.subtype (· ∈ S)
  let M := N.map emb
  let A := M ∩ T
  let O := M \ T
  let δ := G.minDegree
  let d := G.degree x
  have hu4 : u ∈ P 4 := by simp [he.part_four]
  have huT : u ∈ T := Finset.mem_union_right _ hu4
  have hwT : w ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _ he.part_two)
  have hxT : x ∈ T := hx.elim (· ▸ huT) (· ▸ hwT)
  have low (y : V) : y ∈ X ↔ y ∈ T ∧ G.degree y = T.card - 1 := by
    conv_lhs => rw [he.low]
    exact Finset.mem_filter
  have XT : X ⊆ T := fun y hy ↦ ((low y).mp hy).1
  have internal (y : V) (hy : y ∈ T) : T.card - 1 ≤ (G.neighborFinset y ∩ B).card :=
    CycleBlowupInternalNeighbors hP y hy
  have high (y : V) (hy : y ∈ T) (hyX : y ∉ X) : T.card ≤ G.degree y := by
    have near := (internal y hy).trans (Finset.card_le_card Finset.inter_subset_left)
    rw [G.card_neighborFinset_eq_degree] at near
    have ne : G.degree y ≠ T.card - 1 := fun eq ↦ hyX ((low y).mpr ⟨hy, eq⟩)
    omega
  have info {y : V} (hy : y ∈ M) :
      y ∈ G.neighborFinset x ∧ y ∉ P 0 ∪ X ∪ {v, u, w} := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨(G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hz).2, z.property⟩
  have avoidsX {y : V} (hy : y ∈ M) : y ∉ X :=
    fun mem ↦ (info hy).2 (Finset.mem_union_left _ (Finset.mem_union_right _ mem))
  have subA : A ⊆ T \ X := by
    intro y hy
    obtain ⟨hyM, hyT⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_sdiff.mpr ⟨hyT, avoidsX hyM⟩
  have subO : O ⊆ G.neighborFinset x \ B := by
    intro y hy
    obtain ⟨hyM, hyT⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_sdiff.mpr ⟨(info hyM).1, ?_⟩
    intro hyB
    rcases Finset.mem_union.mp ((Finset.mem_union.mp hyB).resolve_right hyT) with hy0 | hy1
    · exact (info hyM).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hy0))
    · have eq : y = v := by simpa only [he.part_one, Finset.mem_singleton] using hy1
      exact (info hyM).2 (Finset.mem_union_right _ (Finset.mem_insert.mpr (.inl eq)))
  have cap (F : Finset V) (k : ℕ) (hk : ∀ y ∈ F, k ≤ G.degree y) :
      F.sum f.val ≤ F.card / ((k : ℚ) + 1/2) := by
    calc
      _ ≤ F.sum (fun _ ↦ 1 / ((k : ℚ) + 1/2)) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [ht]
        exact one_div_le_one_div_of_le (by positivity) (add_le_add (by exact_mod_cast hk y hy) le_rfl)
      _ = _ := by simp [div_eq_mul_inv]
  have inMass := cap A T.card (fun y hy ↦
    high y (Finset.mem_sdiff.mp (subA hy)).1 (Finset.mem_sdiff.mp (subA hy)).2)
  have outMass := cap O δ (fun y _ ↦ G.minDegree_le_degree y)
  have split : O.sum f.val + A.sum f.val = M.sum f.val := by
    rw [add_comm]
    exact Finset.sum_inter_add_sum_sdiff M T f.val
  suffices budget : (A.card : ℚ) / (T.card + 1/2 : ℚ) +
      O.card / ((δ : ℚ) + 1/2) + 1 / ((d : ℚ) + 1/2) ≤ 1 by
    have rat : f.val x + M.sum f.val ≤ 1 := by
      rw [ht x]
      change 1 / ((d : ℚ) + 1/2) + M.sum f.val ≤ 1
      linarith only [inMass, outMass, split, budget]
    change f.val x + (N.map emb).sum f.val ≤ 1 at rat
    rw [Finset.sum_map] at rat
    have real : (f.val x : ℝ) + N.sum (fun z ↦ (f.val z.val : ℝ)) ≤ 1 := by
      exact_mod_cast rat
    have list := (AvailablePaletteMeasure φ x).2
    simp_rw [hφ] at list
    exact (le_sub_iff_add_le.mpr real).trans list
  obtain ⟨lower, _, half, _, du, dw, degreeBound, _⟩ := EssentialCycleBounds h hP he
  change δ + 1 ≤ T.card at lower
  change T.card ≤ 2 * X.card at half
  have δ2 : 2 ≤ δ := (NoSimplicialVertex h).2.1
  have hu := hP.higher_vertices u (Finset.mem_union_right _ hu4)
  have hw := hP.higher_vertices w (Finset.mem_union_left _ he.part_two)
  have dlo : δ + 1 ≤ d := by
    dsimp only [d]
    exact hx.elim (· ▸ hu) (· ▸ hw)
  have dhi : d ≤ 2 * δ := by
    dsimp only [d]
    exact hx.elim (· ▸ du) (· ▸ dw)
  have cnt := Finset.card_sdiff_add_card_eq_card XT
  have ha : 0 < (δ : ℚ) + 1/2 := by positivity
  have hb : 0 < (T.card : ℚ) + 1/2 := by positivity
  have hc : 0 < (d : ℚ) + 1/2 := by positivity
  by_cases hxX : x ∈ X
  · have dx : d = T.card - 1 := ((low x).mp hxX).2
    have full : G.neighborFinset x ∩ B = G.neighborFinset x := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      rw [G.card_neighborFinset_eq_degree]
      change d ≤ _
      rw [dx]
      exact internal x hxT
    have inside : G.neighborFinset x ⊆ B := Finset.inter_eq_left.mp full
    have empty : O = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hyN, hyB⟩ := Finset.mem_sdiff.mp (subO hy)
      exact hyB (inside hyN)
    rw [empty, Finset.card_empty, Nat.cast_zero, zero_div, add_zero]
    have cntA := Finset.card_le_card subA
    clear * - dx dlo δ2 half cntA cnt hc hb lower
    have atwo : (A.card : ℚ) + 2 ≤ T.card := by
      exact_mod_cast (show A.card + 2 ≤ T.card by omega)
    have nd : (T.card : ℚ) = d + 1 := by exact_mod_cast (show T.card = d + 1 by omega)
    have dd : (3 : ℚ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    have demand : 1 / ((d : ℚ) + 1/2) ≤ 2 / ((T.card : ℚ) + 1/2) := by
      apply (div_le_div_iff₀ hc hb).mpr
      linarith only [nd, dd]
    calc
      _ ≤ A.card / ((T.card : ℚ) + 1/2) + 2 / ((T.card : ℚ) + 1/2) :=
        add_le_add le_rfl demand
      _ ≤ 1 := by rw [← add_div, div_le_iff₀ hb]; linarith only [atwo]
  · have xin : x ∉ A := fun mem ↦ G.notMem_neighborFinset_self x
        (info (Finset.mem_inter.mp mem).1).1
    have more : insert x A ⊆ T \ X := Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hxT, hxX⟩) subA
    have count := Finset.card_le_card more
    rw [Finset.card_insert_of_notMem xin] at count
    have outCount := Finset.card_le_card subO
    have nc := Finset.card_sdiff_add_card_inter (G.neighborFinset x) B
    rw [G.card_neighborFinset_eq_degree] at nc
    change _ = d at nc
    have inCount := internal x hxT
    have ac : (A.card : ℚ) + X.card + 1 ≤ T.card := by
      exact_mod_cast (show A.card + X.card + 1 ≤ T.card by omega)
    have oc : (O.card : ℚ) + T.card ≤ d + 1 := by
      exact_mod_cast (show O.card + T.card ≤ d + 1 by omega)
    by_cases small : X.card ≤ δ - 1
    · have smallBound := SmallLowDegreePalette δ T.card X.card d δ2 lower half small dlo
          (degreeBound x hxT hxX).le
      have den : (δ : ℚ) + 1/2 ≤ T.card + (1/2 : ℚ) :=
        add_le_add (by exact_mod_cast (show δ ≤ T.card by omega)) le_rfl
      have cheap := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℚ) A.card) ha den
      have together : (A.card : ℚ) / ((δ : ℚ) + 1/2) + O.card / ((δ : ℚ) + 1/2) ≤
          ((d : ℚ) - X.card) / ((δ : ℚ) + 1/2) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ ha.le
        linarith only [ac, oc]
      linarith only [cheap, together, smallBound]
    · have large : δ ≤ X.card := by omega
      have size : δ + 2 ≤ T.card := by
        by_cases huX : u ∈ X
        · have eq := ((low u).mp huX).2
          change δ + 1 ≤ G.degree u at hu
          omega
        by_cases hwX : w ∈ X
        · have eq := ((low w).mp hwX).2
          change δ + 1 ≤ G.degree w at hw
          omega
        have ne : u ≠ w := fun e ↦ Finset.disjoint_left.mp
          (hP.disjoint (by decide : (4 : Fin 5) ≠ 2)) (e ▸ hu4) he.part_two
        have sub : insert u (insert w X) ⊆ T :=
          Finset.insert_subset huT (Finset.insert_subset hwT XT)
        have sz := Finset.card_le_card sub
        have fresh : u ∉ insert w X := fun hz ↦ (Finset.mem_insert.mp hz).elim ne huX
        rw [Finset.card_insert_of_notMem fresh, Finset.card_insert_of_notMem hwX] at sz
        omega
      have bound := LargeLowDegreePalette δ T.card X.card d large (by omega) size
        (high x hxT hxX) dhi
      have ab := div_le_div_of_nonneg_right (show (A.card : ℚ) ≤ T.card - (X.card : ℚ) - 1
        by linarith only [ac]) hb.le
      have ob := div_le_div_of_nonneg_right (show (O.card : ℚ) ≤ d + 1 - (T.card : ℚ)
        by linarith only [oc]) ha.le
      linarith only [ab, ob, bound]
