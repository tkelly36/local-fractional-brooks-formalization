import Tablet.Demand
import Tablet.FractionalColoring
import Tablet.SelectMinimumBrooksCounterexample
import Tablet.TightBrooksCounterexample
import Tablet.BaseCliqueOutsidePositive
import Tablet.BaseCliqueThroughVertex
import Tablet.BaseCliqueIncidences
import Tablet.MinimumDegreeThree
import Tablet.BaseCliqueStructuralBounds
import Tablet.LostColorAverage
import Tablet.FinishingInequality

open MeasureTheory
open scoped BigOperators Classical

-- [TABLET NODE: LocalFractionalBrooks]
theorem LocalFractionalBrooks {V : Type*} [Fintype V] (G : SimpleGraph V) (f : Demand V)
    (hdeg : ∀ v, f.val v ≤ 1 / ((G.degree v : ℚ) + 1 / 2))
    (hclique : ∀ K : Finset V, G.IsClique (K : Set V) → (∑ v ∈ K, f.val v) ≤ 1) :
    ∃ φ : FractionalColoring G, ∀ v, (f.val v : ℝ) ≤ volume.real (φ.colors v) := by
-- BODY
  by_contra hbad
  obtain ⟨W, inst, H, g, hg⟩ := SelectMinimumBrooksCounterexample G f ⟨hdeg, hclique⟩ hbad
  let _ : Fintype W := inst
  obtain ⟨j, ht, hj⟩ := TightBrooksCounterexample hg
  let _ : Nonempty W := (NoSimplicialVertex hj).1
  obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
  let K := insert v ((H.neighborFinset v).filter (fun w ↦ H.degree w = H.minDegree))
  have hK : BaseClique H K := (BaseCliqueThroughVertex hj hv.symm).1
  let A := (BaseCliqueNeighbors H K).1
  let U := (BaseCliqueNeighbors H K).2
  let δ := H.minDegree
  let k := K.card
  let ℓ := δ + 1 - k - A.card
  let x (u : W) := (K.filter (fun w ↦ H.Adj u w)).card
  let a : ℚ := (δ : ℚ) + 1 / 2
  let B : ℚ := ((ℓ : ℚ) + 1 / 2) / (a + 1) - k / ((a + 1) * a)
  let F (u : W) : ℚ :=
    let d : ℚ := H.degree u
    ((x u : ℚ) * (d + 1 / 2 - k) + (k : ℚ) / 2) / (k * (d + 1 / 2) * (d + 1 - x u))
  have hℓpos : 0 < ℓ := BaseCliqueOutsidePositive hj ht hK
  have hδ : 3 ≤ δ := MinimumDegreeThree hj ht
  obtain ⟨hℓ, _, hxℓ⟩ := BaseCliqueStructuralBounds hj ht hK hℓpos hδ
  obtain ⟨hka, _, hxs, hc⟩ := BaseCliqueIncidences hK
  have hk := (BaseCliqueSize hj hK).2
  have hkl : k + ℓ ≤ δ + 1 := by
    change k + A.card ≤ δ + 1 at hka
    dsimp [ℓ]
    omega
  have hsum : (∑ u ∈ U, x u) = ℓ * k := hc
  have hB : B < ∑ u ∈ U, F u := LostColorAverage hj ht hK
  have hpoint (u) (hu : u ∈ U) : F u ≤ (x u : ℚ) / (ℓ * (k : ℚ)) * B := by
    have hu' : u ∉ K ∧ (∃ w ∈ K, H.Adj u w) ∧ ∃ w ∈ K, ¬ H.Adj u w := by
      simpa only [U, BaseCliqueNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using hu
    obtain ⟨huK, ⟨w, hw, huw⟩, _⟩ := hu'
    have hd : δ + 1 ≤ H.degree u := by
      have hm : δ ≤ H.degree u := H.minDegree_le_degree u
      by_contra hn
      have he : H.degree u = δ := by omega
      have hcanon := (BaseCliqueThroughVertex hj (hK.degree_eq w hw)).2 K hK hw
      apply huK
      rw [hcanon]
      simp [H.mem_neighborFinset, huw.symm, he, δ]
    exact FinishingInequality δ ℓ k (x u) (H.degree u) hδ hℓ hk hkl
      (hxs u hu).1 (hxℓ u hu) (hxs u hu).2 hd
  have hs : (∑ u ∈ U, (x u : ℚ)) = (ℓ : ℚ) * (k : ℚ) := by exact_mod_cast hsum
  have hn : (ℓ : ℚ) * (k : ℚ) ≠ 0 := by
    have hkpos : 0 < k := by
      change δ + 1 ≤ 2 * k at hk
      omega
    positivity
  have hle : (∑ u ∈ U, F u) ≤ B := calc
    _ ≤ ∑ u ∈ U, (x u : ℚ) / (ℓ * (k : ℚ)) * B := Finset.sum_le_sum hpoint
    _ = B := by rw [← Finset.sum_mul, ← Finset.sum_div, hs, div_self hn, one_mul]
  exact (not_lt_of_ge hle) hB
