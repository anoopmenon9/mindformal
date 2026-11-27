import MindFormal.Equations.RationalMind
import MindFormal.Tools.RetellingSeparation.SmoothStep

set_option linter.style.header false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set RetellingSeparation
open scoped NNReal

/-- An admitted trace function: zero at zero, smooth, nondecreasing,
and exactly one once the moving trace exceeds one. -/
def plateauPresence (r : Unit → ℝ) : ℝ := step (r ())

theorem plateauPresence_deriv (r : Unit → ℝ) :
    HasFDerivAt plateauPresence
      (stepSlope (r ()) • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r :=
  (step_deriv (r ())).comp_hasFDerivAt r
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt

theorem plateauPresence_fderiv (r : Unit → ℝ) (hr : 0 ≤ r) :
    fderivWithin ℝ plateauPresence {r | 0 ≤ r} r =
      stepSlope (r ()) • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ) :=
  (plateauPresence_deriv r).hasFDerivWithinAt.fderivWithin
    (orthant_uniqueDiffOn Unit r hr)

theorem plateauPresence_local : LocallyLipschitz plateauPresence :=
  step_lipschitz.locallyLipschitz.comp (LipschitzWith.eval ()).locallyLipschitz

theorem plateauPresence_derivative_regular :
    LipschitzOnBalls (fderivWithin ℝ plateauPresence {r | 0 ≤ r}) {r | 0 ≤ r} := by
  let L : ℝ →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj ())
  have hp : LocallyLipschitz (fun r : Unit → ℝ ↦ r ()) :=
    (LipschitzWith.eval ()).locallyLipschitz
  have he := L.lipschitzWith.locallyLipschitz.comp
    (stepSlope_lipschitz.locallyLipschitz.comp hp)
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz he {r | 0 ≤ r} R hR
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
  rw [plateauPresence_fderiv r hr.1,plateauPresence_fderiv s hs.1]
  exact hK.dist_le_mul r hr s hs

theorem plateauPresence_growth : PrimitiveGrowth plateauPresence {r | 0 ≤ r} := by
  refine ⟨1,by norm_num,fun r _ ↦ ?_⟩
  change ‖step (r ())‖ ≤ 1 * (1 + ‖r‖)
  rw [Real.norm_eq_abs,abs_of_nonneg (step_bounds _).1]
  exact (step_bounds _).2.trans (by nlinarith [norm_nonneg r])

theorem plateauPresence_on_plateau (r : Unit → ℝ) (hr : 1 ≤ r ()) :
    plateauPresence r = 1 ∧ canonicalPresenceGradient plateauPresence r = 0 := by
  have hn : 0 ≤ r := fun _ ↦ by simpa using (show 0 ≤ r () by linarith)
  refine ⟨step_of_one_le hr,?_⟩
  funext l
  simp [canonicalPresenceGradient,plateauPresence_fderiv r hn,stepSlope,
    clip_of_one_le hr]

end
end MindFormal.A876HistoryRepair
