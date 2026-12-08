import Tablet.MinimumBrooksCounterexample

open MeasureTheory

universe u

-- [TABLET NODE: SelectMinimumBrooksCounterexample]
theorem SelectMinimumBrooksCounterexample {V : Type u} [Fintype V]
    (G : SimpleGraph V) (f : Demand V) (hadm : AdmissibleBrooksDemand G f)
    (hbad : ¬ ∃ φ : FractionalColoring G, ∀ v, (f.val v : ℝ) ≤ volume.real (φ.colors v)) :
    ∃ (W : Type u) (inst : Fintype W) (H : SimpleGraph W) (g : Demand W),
      @MinimumBrooksCounterexample W inst H g := by
-- BODY
  classical
  let bad (n : ℕ) := ∃ (W : Type u) (inst : Fintype W) (H : SimpleGraph W) (g : Demand W),
    @Fintype.card W inst = n ∧ @AdmissibleBrooksDemand W inst H g ∧
      ¬ ∃ φ : FractionalColoring H, ∀ w, (g.val w : ℝ) ≤ volume.real (φ.colors w)
  have he : ∃ n, bad n := ⟨_, V, inferInstance, G, f, rfl, hadm, hbad⟩
  obtain ⟨W, inst, H, g, hc, ha, hn⟩ := Nat.find_spec he
  let _ := inst
  refine ⟨W, inst, H, g, ha, hn, ?_⟩
  intro X instX hlt J j hj
  by_contra hJ
  exact (Nat.find_min he (hc ▸ hlt)) ⟨X, instX, J, j, rfl, hj, hJ⟩
