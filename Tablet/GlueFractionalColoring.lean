import Tablet.AvailablePalette

-- [TABLET NODE: GlueFractionalColoring]
theorem GlueFractionalColoring {V : Type*} {G : SimpleGraph V} {S : Set V}
    (φ : FractionalColoring (G.induce S)) (ψ : FractionalColoring (G.induce Sᶜ))
    (hlists : ∀ v : (Sᶜ : Set V), ψ.colors v ⊆ AvailablePalette φ v.val) :
    ∃ θ : FractionalColoring G,
      (∀ v : S, θ.colors v.val = φ.colors v) ∧
        (∀ v : (Sᶜ : Set V), θ.colors v.val = ψ.colors v) := by
-- BODY
  classical
  let P (v : V) := if h : v ∈ S then φ.colors ⟨v, h⟩ else ψ.colors ⟨v, h⟩
  have hleft (v : S) : P v.val = φ.colors v := dif_pos v.property
  have hright (v : (Sᶜ : Set V)) : P v.val = ψ.colors v := dif_neg v.property
  have hcross (u : (Sᶜ : Set V)) (v : S) (h : G.Adj u.val v.val) :
      Disjoint (P u.val) (P v.val) := by
    rw [hright, hleft]
    exact Set.disjoint_left.mpr fun x hx hφ ↦
      (hlists u hx).2 (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨h, hφ⟩⟩)
  refine ⟨⟨P, ?_, ?_, ?_⟩, hleft, hright⟩
  · intro v
    by_cases h : v ∈ S
    · exact hleft ⟨v, h⟩ ▸ φ.in_unit ⟨v, h⟩
    · exact hright ⟨v, h⟩ ▸ ψ.in_unit ⟨v, h⟩
  · intro v
    by_cases h : v ∈ S
    · exact hleft ⟨v, h⟩ ▸ φ.measurable ⟨v, h⟩
    · exact hright ⟨v, h⟩ ▸ ψ.measurable ⟨v, h⟩
  · intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [hleft ⟨u, hu⟩, hleft ⟨v, hv⟩]
      exact φ.adj_disjoint (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv
    · exact (hcross ⟨v, hv⟩ ⟨u, hu⟩ huv.symm).symm
    · exact hcross ⟨u, hu⟩ ⟨v, hv⟩ huv
    · rw [hright ⟨u, hu⟩, hright ⟨v, hv⟩]
      exact ψ.adj_disjoint (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv
