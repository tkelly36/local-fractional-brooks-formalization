import Tablet.BaseCliqueIncidences
import Tablet.BaseCliqueSize
import Tablet.DangerousCycleClassification
import Tablet.ExtractDangerousCycleBlowup

open scoped Classical

-- [TABLET NODE: BaseCliqueStructuralBounds]
theorem BaseCliqueStructuralBounds {V : Type*} [Fintype V] {G : SimpleGraph V} {f : Demand V}
    (h : MinimumBrooksCounterexample G f) (ht : ∀ x, f.val x = 1 / ((G.degree x : ℚ) + 1 / 2))
    {K : Finset V} (hK : BaseClique G K)
    (hℓpos : 0 < G.minDegree + 1 - K.card - (BaseCliqueNeighbors G K).1.card)
    (hδ : 3 ≤ G.minDegree) :
    let (A, U) := BaseCliqueNeighbors G K
    let ℓ := G.minDegree + 1 - K.card - A.card
    2 ≤ ℓ ∧ 2 * ℓ ≤ G.minDegree + 1 ∧
      ∀ u ∈ U, (K.filter (fun v ↦ G.Adj u v)).card ≤ ℓ := by
-- BODY
  let A := (BaseCliqueNeighbors G K).1
  let U := (BaseCliqueNeighbors G K).2
  let ℓ := G.minDegree + 1 - K.card - A.card
  change 2 ≤ ℓ ∧ 2 * ℓ ≤ G.minDegree + 1 ∧
    ∀ u ∈ U, (K.filter (G.Adj u)).card ≤ ℓ
  change 0 < ℓ at hℓpos
  obtain ⟨hKA, hUniform, hPositive, _⟩ := BaseCliqueIncidences hK
  change K.card + A.card ≤ G.minDegree + 1 at hKA
  have hSize := (BaseCliqueSize h hK).2
  have hUpper : 2 * ℓ ≤ G.minDegree + 1 := by
    dsimp only [ℓ]
    omega
  have hEqual (u : V) (hu : u ∈ U) (hCount : ℓ ≤ (K.filter (G.Adj u)).card) :
      (K.filter (G.Adj u)).card = ℓ ∧ 2 * ℓ = G.minDegree := by
    obtain ⟨v, hv, hn⟩ := (Finset.mem_filter.mp hu).2.2.2
    obtain ⟨P, hP, hP0, _, _, hSub, _⟩ :=
      ExtractDangerousCycleBlowup h ht hK hv hn hu hCount
    obtain ⟨hZero, hTwo, _⟩ := DangerousCycleClassification h ht hP
    have hZero' : 2 * (K.filter (G.Adj u)).card = G.minDegree := by
      simpa only [hP0] using hZero
    have hCards : (K.filter (G.Adj u)).card = (P 2).card := by omega
    have hPartTwo : (P 2).card ≤ ℓ :=
      (Finset.card_le_card hSub).trans (hUniform v hv).le
    have hEq := le_antisymm (hCards.le.trans hPartTwo) hCount
    exact ⟨hEq, hEq ▸ hZero'⟩
  refine ⟨?_, hUpper, ?_⟩
  · by_contra! hSmall
    have hOne : ℓ = 1 := by omega
    obtain ⟨v, hv⟩ := hK.nonempty
    have hNeighbors : (U.filter (G.Adj v)).card = ℓ := hUniform v hv
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hNeighbors.symm ▸ hℓpos)
    have huU : u ∈ U := (Finset.mem_filter.mp hu).1
    have hCount : ℓ ≤ (K.filter (G.Adj u)).card := hOne.symm ▸ (hPositive u huU).1
    have hDegree := (hEqual u huU hCount).2
    omega
  · intro u hu
    by_cases hCount : ℓ ≤ (K.filter (G.Adj u)).card
    · exact (hEqual u hu hCount).1.le
    · exact (lt_of_not_ge hCount).le
