import Tablet.AvailablePalette

-- [TABLET NODE: SwitchablePalette]
def SwitchablePalette {V : Type*} {G : SimpleGraph V} {K : Set V}
    (φ : FractionalColoring (G.induce Kᶜ)) (u : (Kᶜ : Set V)) (v : V) : Set ℝ :=
-- BODY
  φ.colors u \ ((⋃ w ∈ K, AvailablePalette φ w) ∪
    ⋃ w : (Kᶜ : Set V), ⋃ (_ : w ≠ u ∧ G.Adj v w.val), φ.colors w)
