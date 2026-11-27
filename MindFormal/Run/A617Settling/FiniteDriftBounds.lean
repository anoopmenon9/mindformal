import MindFormal.Run.PhysicalNonexplosion
import MindFormal.Equations.BoxCoefficients
set_option linter.style.header false

/-! Bounded localized drift of every existing fixed-record response.
Its bound comes from its continuous path and the original coefficients. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory

theorem physical_fixed_drift_bound {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    {H U : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U)
    (u q : ℝ → C → ℝ) (s : MindState C n T Λ)
    (w x : C(HorizonTime H, MindState C n T Λ))
    (hx : PhysicalFixedSolution hH d u q s w x)
    (hu : ∀ t : HorizonTime H, ‖u t‖ ≤ U)
    (hun : ∀ t : HorizonTime H, 0 ≤ u t)
    (hq : ∀ (t : HorizonTime H) i, q t i ∈ ({0,1} : Set ℝ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : HorizonTime H,
      ‖assembledDrift d (u t) (q t) (x t)‖ ≤ K := by
  refine ⟨fullBoxDriftBound d hd U ‖x‖,
    fullBoxDriftBound_nonneg d hd hU (norm_nonneg x),fun t ↦ ?_⟩
  apply physicalDrift_box_bound d hd hU (norm_nonneg x) _ _ _
    (hu t) ?_ (x.norm_coe_le_norm t) (hun t) (hq t) (hx.2.1 t).2
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rcases hq t i with hi | hi
  · rw [hi]; norm_num
  · simp only [mem_singleton_iff] at hi
    rw [hi]; norm_num

end
end MindFormal.A617Settling
