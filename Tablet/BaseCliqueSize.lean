import Tablet.BaseCliqueThroughVertex
import Tablet.MinimumNeighborCount

open scoped Classical

-- [TABLET NODE: BaseCliqueSize]
theorem BaseCliqueSize {V : Type*} [Fintype V] {G : SimpleGraph V}
    {f : Demand V} (h : MinimumBrooksCounterexample G f) {K : Finset V} (hK : BaseClique G K) :
    ((G.minDegree : ℚ) + 1 / 2) / 2 < (K.card : ℚ) ∧ G.minDegree + 1 ≤ 2 * K.card := by
-- BODY
  obtain ⟨v, hvK⟩ := hK.nonempty
  have hv := hK.degree_eq v hvK
  let N := G.neighborFinset v
  let L := N.filter (fun u ↦ G.degree u = G.minDegree)
  let H := N.filter (fun u ↦ G.minDegree < G.degree u)
  have hK_eq : K = insert v L := (BaseCliqueThroughVertex h hv).2 K hK hvK
  have hvL : v ∉ L := fun hvL ↦ G.notMem_neighborFinset_self v (Finset.mem_filter.mp hvL).1
  have hK_card : K.card = L.card + 1 := by
    rw [hK_eq, Finset.card_insert_of_notMem hvL]
  have hcomp : N.filter (fun u ↦ ¬ G.minDegree < G.degree u) = L := by
    refine Finset.filter_congr fun u _ ↦ ⟨?_, ?_⟩
    · intro hu
      exact le_antisymm (le_of_not_gt hu) (G.minDegree_le_degree u)
    · intro hu
      rw [hu]
      exact lt_irrefl _
  have hsplit := Finset.card_filter_add_card_filter_not (s := N) (fun u ↦ G.minDegree < G.degree u)
  rw [hcomp] at hsplit
  change H.card + L.card = N.card at hsplit
  rw [show N.card = G.minDegree from (G.card_neighborFinset_eq_degree v).trans hv] at hsplit
  have hcard : K.card + H.card = G.minDegree + 1 := by omega
  have hcardQ : (K.card : ℚ) + (H.card : ℚ) = (G.minDegree : ℚ) + 1 := by
    exact_mod_cast hcard
  have hH : (H.card : ℚ) < ((G.minDegree : ℚ) + 3 / 2) / 2 := by
    simpa only [N, H, hv] using MinimumNeighborCount h v hv
  have hsize : ((G.minDegree : ℚ) + 1 / 2) / 2 < (K.card : ℚ) := by
    linarith only [hcardQ, hH]
  refine ⟨hsize, ?_⟩
  have hltQ : (G.minDegree : ℚ) < 2 * (K.card : ℚ) := by linarith only [hsize]
  have hlt : G.minDegree < 2 * K.card := by exact_mod_cast hltQ
  exact Nat.succ_le_of_lt hlt
