import Tablet.AvailablePalette

-- [TABLET NODE: SpecialPalette]
def SpecialPalette {V : Type*} {G : SimpleGraph V} {K : Set V}
    (φ : FractionalColoring (G.induce Kᶜ)) (u : V) : Set ℝ :=
-- BODY
  (⋃ v ∈ K ∩ G.neighborSet u, AvailablePalette φ v) \
    (⋃ v ∈ K \ G.neighborSet u, AvailablePalette φ v)
