import Tablet.EssentialCycleBounds
import Tablet.NonTurtleTiedNeighborCount

open scoped Classical

-- [TABLET NODE: ExceptionalEndpointOutsideDemand]
theorem ExceptionalEndpointOutsideDemand {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ z, f.val z = 1 / ((G.degree z : ℚ) + 1 / 2))
    {P : Fin 5 → Finset V} (hP : DangerousCycleBlowup G f P) {v u w : V} {X : Finset V}
    (he : EssentialCycleRestriction G P v u w X) (hnot : ¬ Turtle G f P)
    {x y : V} (hxy : (x = u ∧ y = w) ∨ (x = w ∧ y = u))
    (one : (P 2).card = 1) (order : G.degree x ≤ G.degree y)
    (tie : G.degree x = G.degree y →
      ((G.neighborFinset x).filter (fun z ↦ G.degree z = G.minDegree)).card ≤
      ((G.neighborFinset y).filter (fun z ↦ G.degree z = G.minDegree)).card)
    (nEq : (P 2 ∪ P 3 ∪ P 4).card = G.minDegree + 2) (mEq : X.card = G.minDegree)
    (dx : G.degree x = 2 * G.minDegree) {O : Finset V}
    (subO : O ⊆ G.neighborFinset x \ (P 2 ∪ P 3 ∪ P 4)) (osz : O.card ≤ G.minDegree) :
    G.minDegree = 2 ∧ O.sum f.val ≤ 24 / 35 := by
-- BODY
  let δ := G.minDegree
  let T := P 2 ∪ P 3 ∪ P 4
  change T.card = δ + 2 at nEq
  change X.card = δ at mEq
  change G.degree x = 2 * δ at dx
  obtain ⟨_, _, _, sizes, du, dw, _⟩ := EssentialCycleBounds h hP he
  change (P 0).card + (P 2).card ≤ δ at sizes
  have s20 := hP.size_two
  have δ2 : 2 ≤ δ := by omega
  have dy : G.degree y = 2 * δ := by
    have hi : G.degree y ≤ 2 * δ := hxy.elim (fun e ↦ e.2 ▸ dw) (fun e ↦ e.2 ▸ du)
    omega
  have ux : u ∈ P 4 := by simp [he.part_four]
  have uw : u ≠ w := fun eq ↦ Finset.disjoint_left.mp
    (hP.disjoint (by decide : (4 : Fin 5) ≠ 2)) (eq ▸ ux) he.part_two
  have ends : x ∈ T ∧ y ∈ T ∧ x ≠ y := by
    have hu : u ∈ T := Finset.mem_union_right _ ux
    have hw : w ∈ T := Finset.mem_union_left _ (Finset.mem_union_left _ he.part_two)
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hu, hw, uw⟩
    · exact ⟨hw, hu, uw.symm⟩
  have low {z : V} (hz : z ∈ X) : z ∈ T ∧ G.degree z = T.card - 1 := by
    rw [he.low] at hz
    exact Finset.mem_filter.mp hz
  have notLow {z : V} (hz : G.degree z = 2 * δ) : z ∉ X := by
    intro mem
    have deg := (low mem).2
    omega
  have fresh : x ∉ insert y X := fun mem ↦ (Finset.mem_insert.mp mem).elim ends.2.2 (notLow dx)
  have hyX := notLow dy
  have whole : insert x (insert y X) = T := by
    apply Finset.eq_of_subset_of_card_le
      (Finset.insert_subset ends.1 (Finset.insert_subset ends.2.1 (fun z hz ↦ (low hz).1)))
    rw [Finset.card_insert_of_notMem fresh, Finset.card_insert_of_notMem hyX, mEq, nEq]
  have mass : 1 < T.sum f.val := hP.overweight
  rw [← whole, Finset.sum_insert fresh, Finset.sum_insert hyX, ht x, ht y,
    dx, dy, Nat.cast_mul, Nat.cast_ofNat] at mass
  have cap (F : Finset V) (k : ℕ) (hk : ∀ z ∈ F, k ≤ G.degree z) :
      F.sum f.val ≤ F.card / ((k : ℚ) + 1/2) := by
    simpa only [nsmul_eq_mul, mul_one_div] using Finset.sum_le_card_nsmul F f.val
      (1 / ((k : ℚ) + 1/2)) (fun z hz ↦ ht z ▸ one_div_le_one_div_of_le (by positivity)
        (add_le_add (by exact_mod_cast hk z hz) le_rfl))
  have lowMass := cap X (δ+1) (fun z hz ↦ by have := (low hz).2; omega)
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
  have degx : G.degree x = 4 := by omega
  have degy : G.degree y = 4 := by omega
  have both : G.degree u = 4 ∧ G.degree w = 4 := by
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨degx,degy⟩
    · exact ⟨degy,degx⟩
  have zeroOne : (P 0).card = 1 := by omega
  have ties := tie (degx.trans degy.symm)
  change G.minDegree = 2 at two
  rw [two] at ties osz
  have lowCount := NonTurtleTiedNeighborCount hP he hnot two (mEq.trans two)
    zeroOne both.1 both.2 hxy ties
  let L := O.filter (fun z ↦ G.degree z = 2)
  let R := O \ L
  have lsub : L ⊆ (G.neighborFinset x).filter (fun z ↦ G.degree z = 2) := by
    intro z hz
    obtain ⟨ho, hd⟩ := Finset.mem_filter.mp hz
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
  have c1 : (L.card : ℚ) ≤ 1 := by exact_mod_cast lsz
  have c2 : (R.card : ℚ) + L.card ≤ 2 := by exact_mod_cast (show R.card + L.card ≤ 2 by omega)
  refine ⟨two, ?_⟩
  norm_num at rs ls ⊢
  linarith only [c1, c2, rs, ls, sum]
