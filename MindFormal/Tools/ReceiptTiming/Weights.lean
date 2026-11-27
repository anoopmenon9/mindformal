import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open MeasureTheory

/-- W2.4's undivided weight. It is defined also when presence vanishes.
Reward and cost use their own rate η and their own signed comparison read. -/
def scalarWeight (η τ H : ℝ) (C : ℝ → ℝ) (t : ℝ) : ℝ :=
  η*C t*Real.exp (η/2*(C H^2-C t^2)-η/τ*(∫ s in t..H, C s^2))

/-- The derivative is computed before any division by presence. -/
theorem scalarWeight_derivative (η τ H : ℝ) (C : ℝ → ℝ) (t C' : ℝ)
    (hc : Continuous C) (hd : HasDerivAt C C' t) :
    HasDerivAt (scalarWeight η τ H C)
      (η*Real.exp (η/2*(C H^2-C t^2)-η/τ*(∫ s in t..H, C s^2))*
        (C'-η*C t^2*C'+η/τ*C t^3)) t := by
  have he := intervalIntegral.integral_hasDerivAt_left
    ((hc.pow 2).intervalIntegrable t H) (hc.pow 2).stronglyMeasurable.stronglyMeasurableAtFilter
    (hc.pow 2).continuousAt
  have hpow := hd.pow 2
  have hexp := (((hpow.const_sub (C H^2)).const_mul (η/2)).sub
    (he.const_mul (η/τ))).exp
  have h := (hd.const_mul η).mul hexp
  convert h using 1
  · rfl
  · dsimp
    ring

/-- Dividing only at strictly positive presence yields W2.4. At zero presence
the preceding undivided identity remains the applicable statement. -/
theorem scalarWeight_log_derivative (η τ H : ℝ) (C : ℝ → ℝ) (t C' : ℝ)
    (hη : 0 < η) (hC : 0 < C t) (hc : Continuous C) (hd : HasDerivAt C C' t) :
    deriv (scalarWeight η τ H C) t / scalarWeight η τ H C t =
      C'/C t-η*C t*C'+η/τ*C t^2 := by
  rw [(scalarWeight_derivative η τ H C t C' hc hd).deriv]
  unfold scalarWeight
  have he := Real.exp_ne_zero (η/2*(C H^2-C t^2)-η/τ*(∫ s in t..H, C s^2))
  field_simp [ne_of_gt hη,ne_of_gt hC,he]

end
end MindFormal.ReceiptTiming
