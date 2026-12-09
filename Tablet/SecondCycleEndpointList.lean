import Tablet.EssentialCycleBounds
import Tablet.SmallLowDegreePalette
import Tablet.AvailablePaletteMeasure
import Tablet.Turtle
import Tablet.NoSimplicialVertex
import Tablet.CycleBlowupInternalNeighbors
import Tablet.LargeLowDegreePalette
import Tablet.PartTwoStrictDegreeCap
import Tablet.NonTurtleTiedNeighborCount

open MeasureTheory
open scoped Classical

-- [TABLET NODE: SecondCycleEndpointList]
theorem SecondCycleEndpointList {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) (hnot : ¬ Turtle G f P)
    {x y : V} (hxy : (x = u ∧ y = w) ∨ (x = w ∧ y = u))
    (horder : (x = u ∧ u ∈ X ∧ w ∉ X) ∨ (u ∉ X ∧ w ∉ X ∧
      ((2 ≤ (P 2).card ∧ x = w) ∨ ((P 2).card = 1 ∧ G.degree x ≤ G.degree y ∧
        (G.degree x = G.degree y →
         ((G.neighborFinset x).filter (fun z ↦ G.degree z = G.minDegree)).card ≤
         ((G.neighborFinset y).filter (fun z ↦ G.degree z = G.minDegree)).card)))))
    (φ : FractionalColoring (G.induce (↑(insert x X) : Set V)ᶜ))
    (hφ : ∀ z, volume.real (φ.colors z) = (f.val z.val : ℝ)) :
    (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x) := by
-- BODY
  classical
  let T := P 2 ∪ P 3 ∪ P 4
  let δ := G.minDegree
  let d := G.degree x
  let S : Set V := (↑(insert x X) : Set V)ᶜ
  let N := Finset.univ.filter (fun z : S ↦ G.Adj x z.val)
  let emb := Function.Embedding.subtype (· ∈ S)
  let M := N.map emb
  let A := M ∩ T
  let O := M \ T
  have hu4 : u ∈ P 4 := by simp [he.part_four]
  have hw2 := he.part_two
  have huT : u ∈ T := Finset.mem_union_right _ hu4
  have hwT : w ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _ hw2)
  have uw : u ≠ w := fun e ↦ Finset.disjoint_left.mp
    (hP.disjoint (by decide : (4 : Fin 5) ≠ 2)) (e ▸ hu4) hw2
  have ends {p : V → Prop} (pu : p u) (pw : p w) : p x ∧ p y := by
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨pu,pw⟩
    · exact ⟨pw,pu⟩
  obtain ⟨hxT,hyT⟩ := ends (p := (· ∈ T)) huT hwT
  have ne : x ≠ y := by rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩; exact uw; exact uw.symm
  have miss : ¬ G.Adj x y := by
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact he.nonadj
    · exact fun e ↦ he.nonadj e.symm
  have low (z : V) : z ∈ X ↔ z ∈ T ∧ G.degree z = T.card - 1 := by
    conv_lhs => rw [he.low]
    exact Finset.mem_filter
  have XT : X ⊆ T := fun z hz ↦ ((low z).mp hz).1
  have near (z : V) (hz : z ∈ T) : T.card - 1 ≤ G.degree z := by
    have b := (CycleBlowupInternalNeighbors hP z hz).trans (Finset.card_le_card Finset.inter_subset_left)
    simpa only [G.card_neighborFinset_eq_degree] using b
  have high (z : V) (hz : z ∈ T) (hzX : z ∉ X) : T.card ≤ G.degree z := by
    have := near z hz
    have non : G.degree z ≠ T.card - 1 := fun eq ↦ hzX ((low z).mpr ⟨hz,eq⟩)
    omega
  have info {z : V} (hz : z ∈ M) : z ∈ G.neighborFinset x ∧ z ∉ insert x X := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hz
    exact ⟨(G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp ht).2, t.property⟩
  have subA : A ⊆ T \ X := by
    intro z hz
    obtain ⟨hm,ht⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_sdiff.mpr ⟨ht, fun hX ↦ (info hm).2 (Finset.mem_insert_of_mem hX)⟩
  have ynA : y ∉ A := fun e ↦ miss ((G.mem_neighborFinset _ _).mp (info (Finset.mem_inter.mp e).1).1)
  have xnA : x ∉ A := fun e ↦ G.notMem_neighborFinset_self _ (info (Finset.mem_inter.mp e).1).1
  have subO : O ⊆ G.neighborFinset x \ T := by
    intro z hz
    obtain ⟨hm,ht⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨(info hm).1,ht⟩
  have cap (F : Finset V) (k : ℕ) (hk : ∀ z ∈ F, k ≤ G.degree z) :
      F.sum f.val ≤ F.card / ((k : ℚ)+1/2) := by
    calc
      _ ≤ F.sum (fun _ ↦ 1 / ((k : ℚ)+1/2)) := by
        apply Finset.sum_le_sum
        intro z hz
        rw [ht]
        exact one_div_le_one_div_of_le (by positivity) (add_le_add (by exact_mod_cast hk z hz) le_rfl)
      _ = _ := by simp [div_eq_mul_inv]
  have inMass := cap A T.card (fun z hz ↦
    high z (Finset.mem_sdiff.mp (subA hz)).1 (Finset.mem_sdiff.mp (subA hz)).2)
  have outMass := cap O δ (fun z _ ↦ G.minDegree_le_degree z)
  have split : A.sum f.val + O.sum f.val = M.sum f.val := Finset.sum_inter_add_sum_sdiff M T f.val
  have finish (rat : f.val x + M.sum f.val ≤ 1) : (f.val x : ℝ) ≤ volume.real (AvailablePalette φ x) := by
    change f.val x + (N.map emb).sum f.val ≤ 1 at rat
    rw [Finset.sum_map] at rat
    have real : (f.val x : ℝ) + N.sum (fun z ↦ (f.val z.val : ℝ)) ≤ 1 := by exact_mod_cast rat
    have list := (AvailablePaletteMeasure φ x).2
    simp_rw [hφ] at list
    exact (le_sub_iff_add_le.mpr real).trans list
  apply finish
  rw [ht x]
  change 1 / ((d : ℚ)+1/2) + M.sum f.val ≤ 1
  have budget (b : (A.card : ℚ)/(T.card+1/2 : ℚ) + O.card/((δ : ℚ)+1/2) +
      1/((d : ℚ)+1/2) ≤ 1) : 1/((d : ℚ)+1/2) + M.sum f.val ≤ 1 := by
    linarith only [b, inMass, outMass, split]
  obtain ⟨lower, _, half, sizes, du, dw, degreeBound, inX, _⟩ := EssentialCycleBounds h hP he
  change δ + 1 ≤ T.card at lower
  change T.card ≤ 2 * X.card at half
  change (P 0).card + (P 2).card ≤ δ at sizes
  have δ2 : 2 ≤ δ := (NoSimplicialVertex h).2.1
  have dlo : δ + 1 ≤ d := (ends (p := fun z ↦ δ+1 ≤ G.degree z)
    (hP.higher_vertices u (Finset.mem_union_right _ hu4))
    (hP.higher_vertices w (Finset.mem_union_left _ hw2))).1
  obtain ⟨dhi,yhi⟩ := ends (p := fun z ↦ G.degree z ≤ 2*δ) du dw
  change d ≤ 2*δ at dhi
  have ha : 0 < (δ : ℚ)+1/2 := by positivity
  have hb : 0 < (T.card : ℚ)+1/2 := by positivity
  have hc : 0 < (d : ℚ)+1/2 := by positivity
  have cnt := Finset.card_sdiff_add_card_eq_card XT
  have pair (i j : Fin 5) (hn : i ≠ j) : (P i ∪ P j).card = (P i).card + (P j).card :=
    Finset.card_union_of_disjoint (hP.disjoint hn)
  have tcard : T.card = (P 2 ∪ P 3).card + 1 := by
    dsimp only [T]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hP.disjoint (by decide), hP.disjoint (by decide)⟩), hP.singleton_four]
  have edge (i : Fin 5) {s t : V} (hs : s ∈ P i) (ht : t ∈ P (i+1)) : G.Adj s t := by
    apply hP.consecutive i (Finset.mem_union_left _ hs) (Finset.mem_union_right _ ht)
    rintro rfl
    exact Finset.disjoint_left.mp (hP.disjoint (show i ≠ i+1 by fin_cases i <;> decide)) hs ht
  -- When u is low, the two prescribed parts exhaust its neighborhood.
  rcases horder with ⟨xu,huX,hwX⟩ | ⟨huX,hwX,ord⟩
  · have yw : y = w := by rcases hxy with a | a; exact a.2; exact (uw (xu.symm.trans a.1)).elim
    have dEq : d = T.card - 1 := by change G.degree x = _; rw [xu]; exact ((low u).mp huX).2
    have equal := (inX huX).1
    have full : P 0 ∪ P 3 = G.neighborFinset x := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [xu, G.mem_neighborFinset]
        exact (Finset.mem_union.mp hz).elim (edge 4 hu4) (fun hz3 ↦ (edge 3 hz3 hu4).symm)
      · rw [G.card_neighborFinset_eq_degree, pair 0 3 (by decide), equal]
        change d ≤ _
        rw [dEq,tcard,Nat.add_sub_cancel,pair 2 3 (by decide)]
    have osub : O ⊆ P 0 := by
      intro z hz
      obtain ⟨nb,nt⟩ := Finset.mem_sdiff.mp (subO hz)
      rw [← full] at nb
      exact (Finset.mem_union.mp nb).resolve_right fun hz3 ↦
        nt (Finset.mem_union_left _ (Finset.mem_union_right _ hz3))
    have more := Finset.card_le_card (Finset.insert_subset
      (Finset.mem_sdiff.mpr ⟨hyT,yw ▸ hwX⟩) subA)
    rw [Finset.card_insert_of_notMem ynA] at more
    have osz := Finset.card_le_card osub
    have oc : 2 * O.card ≤ δ := by omega
    have ac : 2 * A.card + 1 ≤ d := by omega
    apply budget
    by_cases dd : 4 ≤ d
    · have dq : (4 : ℚ) ≤ d := by exact_mod_cast dd
      have nd : (T.card : ℚ) = d + 1 := by exact_mod_cast (show T.card = d+1 by omega)
      have ins : 2*(A.card : ℚ)+1 ≤ d := by exact_mod_cast ac
      have outs : 2*(O.card : ℚ) ≤ δ := by exact_mod_cast oc
      have cost : 1/((d : ℚ)+1/2) ≤ (5/4)/((T.card : ℚ)+1/2) := by
        apply (div_le_div_iff₀ hc hb).mpr; linarith only [nd,dq]
      have inside : (A.card : ℚ)/((T.card : ℚ)+1/2)+(5/4)/((T.card : ℚ)+1/2) ≤ 1/2 := by
        rw [← add_div, div_le_iff₀ hb]; linarith only [ins,nd]
      have outside : (O.card : ℚ)/((δ : ℚ)+1/2) ≤ 1/2 := by
        rw [div_le_iff₀ ha]; linarith only [outs]
      linarith only [cost,inside,outside]
    · have e : d = 3 := by omega
      have g : δ = 2 := by omega
      have n : T.card = 4 := by omega
      have ao : A.card ≤ 1 := by omega
      have oo : O.card ≤ 1 := by omega
      rw [e,g,n]
      have aq : (A.card : ℚ) ≤ 1 := by exact_mod_cast ao
      have oq : (O.card : ℚ) ≤ 1 := by exact_mod_cast oo
      norm_num
      linarith only [aq,oq]
  · obtain ⟨hxX,hyX⟩ := ends (p := (· ∉ X)) huX hwX
    -- Neither endpoint contributes colored mass in T: x is uncolored and y is a nonneighbor.
    have nd : T.card ≤ d := high x hxT hxX
    have fresh : x ∉ insert y X := fun h ↦ (Finset.mem_insert.mp h).elim ne hxX
    have sub := Finset.insert_subset hxT (Finset.insert_subset hyT XT)
    have m2 := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem fresh, Finset.card_insert_of_notMem hyX] at m2
    have more := Finset.card_le_card (Finset.insert_subset
      (Finset.mem_sdiff.mpr ⟨hxT,hxX⟩) (Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hyT,hyX⟩) subA))
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim ne xnA),
      Finset.card_insert_of_notMem ynA] at more
    have ac : A.card + X.card + 2 ≤ T.card := by omega
    have inside : T.card ≤ (G.neighborFinset x ∩ T).card + 2 := by
      by_cases xw : x = w
      · have subW : (P 2 ∪ P 3).erase w ⊆ G.neighborFinset x ∩ T := by
          intro z hz
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hz
          refine Finset.mem_inter.mpr ⟨?_, Finset.mem_union_left _ hm⟩
          rw [xw,G.mem_neighborFinset]
          exact hP.consecutive 2 (Finset.mem_union_left _ hw2) hm hne.symm
        have b := Finset.card_le_card subW
        rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hw2)] at b
        omega
      · have xu := hxy.elim And.left (fun e ↦ (xw e.1).elim)
        have one := ord.elim (fun e ↦ (xw e.2).elim) And.left
        have sub3 : P 3 ⊆ G.neighborFinset x ∩ T := by
          intro z hz
          refine Finset.mem_inter.mpr ⟨?_, Finset.mem_union_left _ (Finset.mem_union_right _ hz)⟩
          rw [xu,G.mem_neighborFinset]
          exact (edge 3 hz hu4).symm
        have b := Finset.card_le_card sub3
        rw [pair 2 3 (by decide),one] at tcard
        omega
    have oc : O.card + T.card ≤ d + 2 := by
      have sz := Finset.card_le_card subO
      have e := Finset.card_sdiff_add_card_inter (G.neighborFinset x) T
      rw [G.card_neighborFinset_eq_degree] at e
      change _ = d at e
      omega
    have aq : (A.card : ℚ) + X.card + 2 ≤ T.card := by exact_mod_cast ac
    have oq : (O.card : ℚ) + T.card ≤ d + 2 := by exact_mod_cast oc
    by_cases small : X.card ≤ δ - 1
    · have qb := SmallLowDegreePalette δ T.card X.card d δ2 lower half small dlo
          (degreeBound x hxT hxX).le
      have cheap := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℚ) A.card) ha
        (add_le_add (show (δ : ℚ) ≤ T.card by exact_mod_cast (show δ ≤ T.card by omega)) le_rfl)
      have total : (A.card : ℚ)/((δ : ℚ)+1/2)+O.card/((δ : ℚ)+1/2) ≤
          ((d : ℚ)-X.card)/((δ : ℚ)+1/2) := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ ha.le
        linarith only [aq,oq]
      apply budget
      linarith only [cheap,total,qb]
    have large : δ ≤ X.card := by omega
    by_cases good : δ+3 ≤ T.card ∨ d < 2*δ
    · have qb : (0 : ℚ) ≤ 1 - ((T.card : ℚ) - X.card - 2) / (T.card + 1/2 : ℚ) -
          ((d : ℚ) + 2 - T.card) / ((δ : ℚ) + 1/2) - 1 / ((d : ℚ) + 1/2) := by
        rcases good with big | strict
        · have first := LargeLowDegreePalette δ (T.card - 1) X.card d large
              (by omega) (by omega) (by omega) dhi
          have hn : 1 ≤ T.card := by omega
          rw [Nat.cast_sub hn, Nat.cast_one] at first
          rw [show (T.card : ℚ) - 1 - X.card - 1 = T.card - (X.card : ℚ) - 2 by ring,
            show (d : ℚ) + 1 - (T.card - 1 : ℚ) = d + 2 - (T.card : ℚ) by ring] at first
          have hnq : (1 : ℚ) ≤ T.card := by exact_mod_cast hn
          have num : (0 : ℚ) ≤ T.card - (X.card : ℚ) - 2 := by
            linarith only [aq, Nat.cast_nonneg (α := ℚ) A.card]
          have den : (0 : ℚ) < (T.card : ℚ) - 1 + 1/2 := by linarith only [hnq]
          have cmp := div_le_div_of_nonneg_left num den
            (show (T.card : ℚ) - 1 + 1/2 ≤ T.card + 1/2 by linarith only)
          linarith only [first, cmp]
        · have first := LargeLowDegreePalette δ T.card X.card (d + 1) large
              (by omega) (by omega) (by omega) (by omega)
          simp only [Nat.cast_add, Nat.cast_one] at first
          rw [show (d : ℚ) + 1 + 1 = d + 2 by ring,
            show ((T.card : ℚ) - X.card - 1) / (T.card + 1/2 : ℚ) =
              ((T.card : ℚ) - X.card - 2) / (T.card + 1/2 : ℚ) + 1 / (T.card + 1/2 : ℚ) by
              rw [← add_div]; congr 1; ring] at first
          have ndq : (T.card : ℚ) ≤ d := by exact_mod_cast nd
          have cmp := one_div_le_one_div_of_le hb (add_le_add ndq le_rfl)
          have extra : (0 : ℚ) ≤ 1 / ((d : ℚ) + 1 + 1/2) := by positivity
          linarith only [first, cmp, extra]
      have ab := div_le_div_of_nonneg_right (show (A.card : ℚ) ≤ T.card - (X.card : ℚ) - 2
        by linarith only [aq]) hb.le
      have ob := div_le_div_of_nonneg_right (show (O.card : ℚ) ≤ d + 2 - (T.card : ℚ)
        by linarith only [oq]) ha.le
      apply budget
      linarith only [ab,ob,qb]
    -- Only the extreme size and degree remain. Overweight forces minimum degree two.
    have nEq : T.card = δ+2 := by omega
    have mEq : X.card = δ := by omega
    have dx : d = 2*δ := by omega
    obtain ⟨one,order,tie⟩ : (P 2).card = 1 ∧ G.degree x ≤ G.degree y ∧
        (G.degree x = G.degree y → _ ) := by
      rcases ord with ⟨sz,xw⟩ | hh
      · have strict := PartTwoStrictDegreeCap h hP sz hw2
        change G.degree w < 2*δ at strict
        rw [← xw] at strict
        change d < 2*δ at strict
        omega
      · exact hh
    change d ≤ G.degree y at order
    have dy : G.degree y = 2*δ := by omega
    have whole : insert x (insert y X) = T := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [Finset.card_insert_of_notMem fresh, Finset.card_insert_of_notMem hyX]
      omega
    have mass : 1 < T.sum f.val := hP.overweight
    rw [← whole, Finset.sum_insert fresh, Finset.sum_insert hyX, ht x, ht y] at mass
    change 1 < 1/((d : ℚ)+1/2) + (1/((G.degree y : ℚ)+1/2) + X.sum f.val) at mass
    rw [dx,dy,Nat.cast_mul,Nat.cast_ofNat] at mass
    have lowMass := cap X (δ+1) (fun z hz ↦ by
      have eq := ((low z).mp hz).2
      omega)
    rw [mEq,Nat.cast_add,Nat.cast_one] at lowMass
    have two : δ = 2 := by
      by_contra neq
      have hi : (3 : ℚ) ≤ δ := by exact_mod_cast (show 3 ≤ δ by omega)
      set p : ℚ := 2*(δ : ℚ)+1/2
      set q : ℚ := (δ : ℚ)+1+1/2
      have hp : 0 < p := by dsimp [p]; positivity
      have hq : 0 < q := by dsimp [q]; positivity
      have b : 1 < 2/p + δ/q := by
        rw [show (2 : ℚ)/p = 1/p + 1/p by ring]
        linarith only [mass,lowMass]
      field_simp [hp,hq] at b
      dsimp only [p,q] at b
      nlinarith only [b,hi]
    have degx : G.degree x = 4 := by change d = 4; omega
    have degy : G.degree y = 4 := by omega
    have both : G.degree u = 4 ∧ G.degree w = 4 := by
      rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨degx,degy⟩
      · exact ⟨degy,degx⟩
    have zeroOne : (P 0).card = 1 := by have := hP.size_two; omega
    have ties := tie (degx.trans degy.symm)
    change G.minDegree = 2 at two
    rw [two] at ties
    have lowCount := NonTurtleTiedNeighborCount hP he hnot two (mEq.trans two)
      zeroOne both.1 both.2 hxy ties
    let L := O.filter (fun z ↦ G.degree z = 2)
    let R := O \ L
    have lsub : L ⊆ (G.neighborFinset x).filter (fun z ↦ G.degree z = 2) := by
      intro z hz
      obtain ⟨ho,hd⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (subO ho)).1, hd⟩
    have lsz := (Finset.card_le_card lsub).trans lowCount
    have rs := cap R 3 (fun z hz ↦ by
      obtain ⟨ho,hl⟩ := Finset.mem_sdiff.mp hz
      have ne : G.degree z ≠ 2 := fun eq ↦ hl (Finset.mem_filter.mpr ⟨ho,eq⟩)
      have lo := G.minDegree_le_degree z
      omega)
    have ls := cap L 2 (fun z hz ↦ (Finset.mem_filter.mp hz).2.ge)
    have i : L ⊆ O := Finset.filter_subset _ _
    have sum : R.sum f.val + L.sum f.val = O.sum f.val := Finset.sum_sdiff i
    have cs : R.card + L.card = O.card := Finset.card_sdiff_add_card_eq_card i
    have δeq : δ = 2 := two
    have c1 : (L.card : ℚ) ≤ 1 := by exact_mod_cast lsz
    have c2 : (R.card : ℚ) + L.card ≤ 2 := by exact_mod_cast (show R.card + L.card ≤ 2 by omega)
    have ae : A = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [ae, Finset.sum_empty, zero_add] at split
    change d = 4 at degx
    rw [degx]
    norm_num at rs ls ⊢
    linarith only [c1,c2,rs,ls,sum,split]
