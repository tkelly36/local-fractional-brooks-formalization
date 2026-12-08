import Tablet.Preamble

open scoped Classical

-- [TABLET NODE: OvercoloringDemand]
noncomputable def OvercoloringDemand {V : Type*} [Fintype V] (H : SimpleGraph V) (u : V) : ℚ :=
-- BODY
  let ω := (Finset.univ.filter (fun Q : Finset V ↦ u ∈ Q ∧ H.IsClique (Q : Set V))).sup Finset.card
  1 / max (ω : ℚ) ((H.degree u : ℚ) + 1 / 2)
