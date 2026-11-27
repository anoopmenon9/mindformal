import MindFormal.Tools.RetellingSeparation.SmoothStep
import MindFormal.Equations.RationalMind

set_option linter.style.header false

namespace MindFormal.A695LearningValue.Holding
noncomputable section
open Set RetellingSeparation
open scoped NNReal

/-- The exact C1 cubic plateau used in both holding constructions. -/
def presence (P k : ℝ) (r : Unit → ℝ) : ℝ := P*step (k*r ())
def presenceSlope (P k : ℝ) (r : Unit → ℝ) : ℝ := P*(stepSlope (k*r ())*k)

theorem presence_bounds {P : ℝ} (hP : 0 ≤ P) (k : ℝ) (r : Unit → ℝ) :
    0 ≤ presence P k r ∧ presence P k r ≤ P := by
  have hh := step_bounds (k*r ())
  unfold presence
  exact ⟨mul_nonneg hP hh.1,(mul_le_mul_of_nonneg_left hh.2 hP).trans_eq (mul_one P)⟩

theorem presence_plateau (P k : ℝ) (r : Unit → ℝ) (hr : 1 ≤ k * r ()) :
    presence P k r=P := by rw [presence,step_of_one_le hr,mul_one]

theorem presence_zero (P k : ℝ) : presence P k 0=0 := by
  simp [presence,step_of_nonpos (le_rfl : (0:ℝ)≤0)]

theorem presence_monotone {P k : ℝ} (hP : 0 ≤ P) (hk : 0 ≤ k) :
    Monotone (presence P k) := by
  intro r s hrs
  exact mul_le_mul_of_nonneg_left
    (step_monotone (mul_le_mul_of_nonneg_left (hrs ()) hk)) hP

theorem presence_local (P k : ℝ) : LocallyLipschitz (presence P k) := by
  have he : LocallyLipschitz (fun r : Unit → ℝ ↦ r ()) :=
    (LipschitzWith.eval ()).locallyLipschitz
  exact localLipschitz_real_mul (LocallyLipschitz.const P)
    (step_lipschitz.locallyLipschitz.comp
      (localLipschitz_real_mul (LocallyLipschitz.const k) he))

theorem presence_deriv (P k : ℝ) (r : Unit → ℝ) :
    HasFDerivAt (presence P k)
      (presenceSlope P k r • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ)) r := by
  have hh := ((step_deriv (k*r ())).comp (r ())
    ((hasDerivAt_id (r ())).const_mul k)).const_mul P
  convert hh.comp_hasFDerivAt r
    (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).hasFDerivAt using 1
  · rfl
  · simp only [presenceSlope,mul_one]

theorem presence_fderiv (P k : ℝ) (r : Unit → ℝ) (hr : 0 ≤ r) :
    fderivWithin ℝ (presence P k) {r | 0≤r} r=
      presenceSlope P k r • (ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ) :=
  (presence_deriv P k r).hasFDerivWithinAt.fderivWithin (orthant_uniqueDiffOn Unit r hr)

theorem presenceSlope_local (P k : ℝ) : LocallyLipschitz (presenceSlope P k) := by
  have he : LocallyLipschitz (fun r : Unit → ℝ ↦ r ()) :=
    (LipschitzWith.eval ()).locallyLipschitz
  exact localLipschitz_real_mul (LocallyLipschitz.const P)
    (localLipschitz_real_mul
      (stepSlope_lipschitz.locallyLipschitz.comp
        (localLipschitz_real_mul (LocallyLipschitz.const k) he))
      (LocallyLipschitz.const k))

theorem presence_derivative_regular (P k : ℝ) :
    LipschitzOnBalls (fderivWithin ℝ (presence P k) {r | 0≤r}) {r | 0≤r} := by
  let L : ℝ →L[ℝ] ((Unit → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.proj ())
  have hh := L.lipschitzWith.locallyLipschitz.comp (presenceSlope_local P k)
  intro R hR
  obtain ⟨K,hK⟩ := lipschitzOnBalls_of_locallyLipschitz hh {r | 0≤r} R hR
  refine ⟨K,LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_⟩
  rw [presence_fderiv P k r hr.1,presence_fderiv P k s hs.1]
  exact hK.dist_le_mul r hr s hs

theorem presence_growth {P : ℝ} (hP : 0 ≤ P) (k : ℝ) :
    PrimitiveGrowth (presence P k) {r | 0≤r} := by
  refine ⟨P,hP,fun r _ ↦ ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (presence_bounds hP k r).1]
  exact (presence_bounds hP k r).2.trans (by nlinarith [norm_nonneg r])

end
end MindFormal.A695LearningValue.Holding
