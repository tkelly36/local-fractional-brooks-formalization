import Tablet.OptimizedReduction
import Tablet.TrimFractionalColoring
import Tablet.PaletteCellPartition
import Tablet.MeasurableHall
import Tablet.AvailablePaletteMeasure
import Tablet.RealizeReductionMasses

open MeasureTheory

-- [TABLET NODE: ExistsOptimizedReduction]
theorem ExistsOptimizedReduction {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Set V}
    [Fintype S] [Fintype (Sᶜ : Set V)] (f : Demand S)
    (ψ : FractionalColoring (G.induce S)) (hψ : ∀ u, (f.val u : ℝ) ≤ volume.real (ψ.colors u)) :
    ∃ φ : FractionalColoring (G.induce S), OptimizedReduction f ψ φ := by
-- BODY
  classical
  let I := Finset S × Finset S
  let M := I → ℝ
  let C := PaletteCell ψ.colors
  let mass (T : Finset S) := volume.real (C T)
  let J (φ : FractionalColoring (G.induce S)) (p : I) := C p.1 ∩ PaletteCell φ.colors p.2
  let vec (φ : FractionalColoring (G.induce S)) : M := fun p ↦ volume.real (J φ p)
  obtain ⟨hm, hd, hc, _⟩ := PaletteCellPartition ψ.colors ψ.measurable ψ.in_unit
  have hu (T : Finset S) : C T ⊆ Set.Icc 0 1 := fun _ hx ↦ hx.1
  have hf (T : Finset S) : volume (C T) ≠ ⊤ := measure_ne_top_of_subset (hu T)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

  -- Evaluate the measure of any set whose membership is constant on joint cells.
  have evaluate (φ : FractionalColoring (G.induce S)) (E : Set ℝ) (P : I → Prop)
      [DecidablePred P]
      (hE : E ⊆ Set.Icc 0 1) (hP : ∀ p x, x ∈ J φ p → (x ∈ E ↔ P p)) :
      ∑ p ∈ Finset.univ.filter P, vec φ p = volume.real E := by
    as_aux_lemma =>
      obtain ⟨hm', hd', hc', _⟩ := PaletteCellPartition φ.colors φ.measurable φ.in_unit
      have he : (⋃ p ∈ Finset.univ.filter P, J φ p) = E := by
        ext x
        constructor
        · intro hx
          obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp hx
          exact (hP p x hx).2 (Finset.mem_filter.mp hp).2
        · intro hx
          obtain ⟨T, hT⟩ := Set.mem_iUnion.mp (hc.symm ▸ hE hx)
          obtain ⟨R, hR⟩ := Set.mem_iUnion.mp (hc'.symm ▸ hE hx)
          have hj : x ∈ J φ (T, R) := ⟨hT, hR⟩
          exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hP _ x hj).1 hx⟩, hj⟩
      have hdis : Pairwise (fun p q ↦ Disjoint (J φ p) (J φ q)) := by
        rintro ⟨T, R⟩ ⟨U, Q⟩ h
        by_cases he : T = U
        · subst U
          have hRQ : R ≠ Q := fun e ↦ h (congrArg (fun r ↦ (T, r)) e)
          exact (hd' hRQ).mono Set.inter_subset_right Set.inter_subset_right
        · exact (hd he).mono Set.inter_subset_left Set.inter_subset_left
      rw [← he, measureReal_biUnion_finset₀ (fun _ _ _ _ h ↦ (hdis h).aedisjoint)
        (fun p _ ↦ (hm p.1).inter (hm' p.2))
        (fun p _ ↦ measure_ne_top_of_subset Set.inter_subset_left (hf p.1))]

  let row (b : M) (T : Finset S) := ∑ R, b (T, R)
  let col (b : M) (v : S) := ∑ p ∈ Finset.univ.filter (fun p : I ↦ v ∈ p.2), b p
  have hrow (φ) (T) : row (vec φ) T = mass T := by
    have e := evaluate φ (C T) (fun p ↦ p.1 = T) (hu T) (by
      intro p x hx
      constructor
      · intro ht
        by_contra h
        exact Set.disjoint_left.mp (hd h) hx.1 ht
      · intro h
        simpa only [← h] using hx.1)
    simp only [I, Finset.sum_filter, Fintype.sum_prod_type] at e
    rw [Finset.sum_comm] at e
    simpa [row] using e
  have hcol (φ) (v) : col (vec φ) v = volume.real (φ.colors v) :=
    evaluate φ _ _ (φ.in_unit v) (fun _ _ hx ↦ (hx.2.2 v).symm)
  let cap (p : I) := if p.2 ⊆ p.1 then mass p.1 else 0
  let K : Set M := Set.Icc (fun _ ↦ 0) cap ∩
    ({b | ∀ T, row b T = mass T} ∩ {b | ∀ v, col b v = (f.val v : ℝ)})
  have extract (φ) (hs : ∀ v, φ.colors v ⊆ ψ.colors v)
      (he : ∀ v, volume.real (φ.colors v) = (f.val v : ℝ)) : vec φ ∈ K := by
    refine ⟨⟨fun _ ↦ measureReal_nonneg, ?_⟩, hrow φ, fun v ↦ (hcol φ v).trans (he v)⟩
    intro p
    dsimp only [cap]
    split
    · exact measureReal_mono Set.inter_subset_left (hf p.1)
    · rename_i h
      have hJ : J φ p = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact h fun v hv ↦ (hx.1.2 v).2 (hs v ((hx.2.2 v).1 hv))
      simp [vec, hJ]
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun T ↦ isClosed_eq
        (continuous_finsetSum _ fun R _ ↦ continuous_apply (T, R)) continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun v ↦ isClosed_eq
        (continuous_finsetSum _ fun p _ ↦ continuous_apply p) continuous_const
  obtain ⟨φ₀, h₀⟩ := TrimFractionalColoring f ψ hψ
  have hnonempty : K.Nonempty :=
    ⟨vec φ₀, extract φ₀ (fun v ↦ (h₀ v).1) (fun v ↦ (h₀ v).2)⟩

  -- On a joint cell availability only tests adjacency to the retained label.
  let clear (v : (Sᶜ : Set V)) (p : I) := ∀ u : S, G.Adj v.val u.val → u ∉ p.2
  have available (φ) (v) (p) (x) (hx : x ∈ J φ p) :
      x ∈ AvailablePalette φ v.val ↔ clear v p := by
    constructor
    · intro ha u hadj hu
      exact ha.2 (Set.mem_iUnion₂.mpr ⟨u, hadj, (hx.2.2 u).1 hu⟩)
    · intro h
      refine ⟨hx.2.1, fun hbad ↦ ?_⟩
      obtain ⟨u, hadj, hu⟩ := Set.mem_iUnion₂.mp hbad
      exact h u hadj ((hx.2.2 u).2 hu)
  let A (b : M) := ∑ p ∈ Finset.univ.filter (fun p ↦ ∃ v, clear v p), b p
  let B (b : M) := ∑ v, ∑ p ∈ Finset.univ.filter (clear v), b p
  have hA (φ) : A (vec φ) = volume.real (⋃ v : (Sᶜ : Set V), AvailablePalette φ v.val) :=
    evaluate φ _ _ (Set.iUnion_subset fun _ ↦ Set.sdiff_subset) (fun p x hx ↦ by
      simp only [Set.mem_iUnion]
      exact exists_congr fun v ↦ available φ v p x hx)
  have hB (φ) : B (vec φ) = ∑ v : (Sᶜ : Set V), volume.real (AvailablePalette φ v.val) :=
    Finset.sum_congr rfl fun v _ ↦ evaluate φ _ _ Set.sdiff_subset (available φ v)
  have contA : Continuous A := continuous_finsetSum _ fun p _ ↦ continuous_apply p
  have contB : Continuous B := continuous_finsetSum _ fun v _ ↦
    continuous_finsetSum _ fun p _ ↦ continuous_apply p
  obtain ⟨w, hw, hwmax⟩ := hK.exists_isMaxOn hnonempty contA.continuousOn
  let face := K ∩ {b | A b = A w}
  have hface : IsCompact face := hK.inter_right (isClosed_eq contA continuous_const)
  obtain ⟨b, hb, hbmax⟩ := hface.exists_isMaxOn ⟨w, hw, rfl⟩ contB.continuousOn
  have hbk : b ∈ K := hb.1
  have hzero (T R) (h : ¬ R ⊆ T) : b (T, R) = 0 :=
    le_antisymm (by simpa [cap, h] using hbk.1.2 (T, R)) (hbk.1.1 _)
  obtain ⟨φ, hs, he, hj⟩ := RealizeReductionMasses f ψ b (fun p ↦ hbk.1.1 p)
    hzero hbk.2.1 (fun v ↦ by
      refine Eq.trans ?_ (hbk.2.2 v)
      apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext p
      simp)
  have hvec : vec φ = b := funext fun ⟨T, R⟩ ↦ hj T R
  refine ⟨φ, hs, he, ?_⟩
  intro θ hsub hex
  dsimp only
  rw [← hA θ, ← hA φ, ← hB θ, ← hB φ, hvec]
  have hθ := extract θ hsub hex
  have hab : A b = A w := hb.2
  exact ⟨(hwmax hθ).trans hab.ge, fun h ↦ hbmax (show vec θ ∈ face from ⟨hθ, h.trans hab⟩)⟩
