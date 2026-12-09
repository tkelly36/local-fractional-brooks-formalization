import Tablet.GlueFractionalColoring

-- [TABLET NODE: GlueColoringsOnInducedUnion]
theorem GlueColoringsOnInducedUnion {V : Type*} {G : SimpleGraph V} {S A D : Set V}
    (hD : D = S ∪ A) (hdis : Disjoint A S)
    (φ : FractionalColoring (G.induce S)) (ψ : FractionalColoring (G.induce A))
    (hlists : ∀ a : A, ψ.colors a ⊆ AvailablePalette φ a.val) :
    ∃ θ : FractionalColoring (G.induce D),
      (∀ s : S, θ.colors ⟨s.val, hD.symm ▸ Or.inl s.property⟩ = φ.colors s) ∧
      (∀ a : A, θ.colors ⟨a.val, hD.symm ▸ Or.inr a.property⟩ = ψ.colors a) := by
-- BODY
  subst D
  let D := S ∪ A
  let T : Set D := {v | v.val ∈ S}
  let old (v : T) : S := ⟨v.val.val, v.property⟩
  let back (s : S) : T := ⟨⟨s.val, Or.inl s.property⟩, s.property⟩
  let fresh (v : (Tᶜ : Set D)) : A := ⟨v.val.val, v.val.property.resolve_left v.property⟩
  let pull {B : Set V} {U : Set D} (c : FractionalColoring (G.induce B))
      (h : ∀ u : U, u.val.val ∈ B) : FractionalColoring ((G.induce D).induce U) :=
    { colors u := c.colors ⟨u.val.val, h u⟩
      in_unit u := c.in_unit _
      measurable u := c.measurable _
      adj_disjoint := fun {u v} huv ↦ c.adj_disjoint (u := ⟨_, h u⟩) (v := ⟨_, h v⟩) huv }
  let φ₀ := pull φ (fun u ↦ (old u).property)
  have same (v : D) : AvailablePalette φ₀ v = AvailablePalette φ v.val := by
    unfold AvailablePalette
    congr 1
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun z ↦ Set.subset_iUnion_of_subset (old z) fun _ hz ↦ hz
    · exact Set.iUnion_subset fun z ↦ Set.subset_iUnion_of_subset (back z) fun _ hz ↦ hz
  obtain ⟨θ, ho, hn⟩ := GlueFractionalColoring φ₀ (pull ψ fun u ↦ (fresh u).property)
    (fun u ↦ same u.val ▸ hlists (fresh u))
  exact ⟨θ, fun s ↦ ho (back s), fun a ↦ hn ⟨⟨a.val, Or.inr a.property⟩,
    Set.disjoint_left.mp hdis a.property⟩⟩
