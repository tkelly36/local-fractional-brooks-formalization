import Tablet.FractionalColoring

-- [TABLET NODE: AvailablePalette]
def AvailablePalette {V : Type*} {G : SimpleGraph V} {S : Set V}
    (φ : FractionalColoring (G.induce S)) (v : V) : Set ℝ :=
-- BODY
  Set.Icc 0 1 \ ⋃ u : S, ⋃ (_ : G.Adj v u.val), φ.colors u
