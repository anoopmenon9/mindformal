import MindFormal.Tools.ReceiptTiming.Weights

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open MeasureTheory

/-- The one-present-content coefficient in W2.2 integrates to the exponent
in W2.4. This calculation derives the weight before dividing by presence. -/
theorem scalarWeight_eq_transport (η τ H t : ℝ) (C C' : ℝ → ℝ)
    (hC : Continuous C) (hC' : Continuous C')
    (hd : ∀ s,HasDerivAt C (C' s) s) :
    η*C t*Real.exp (∫ s in t..H,η*C s*(C' s-C s/τ))=
      scalarWeight η τ H C t := by
  have hcc : IntervalIntegrable (fun s ↦ C s*C' s) volume t H :=
    (hC.mul hC').intervalIntegrable _ _
  have hsq : IntervalIntegrable (fun s ↦ C s^2) volume t H :=
    (hC.pow 2).intervalIntegrable _ _
  have hprim : (∫ s in t..H,C s*C' s)=(C H^2-C t^2)/2 := by
    have hder (s : ℝ) : HasDerivAt (fun r ↦ C r^2/2) (C s*C' s) s := by
      convert ((hd s).pow 2).div_const 2 using 1; ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s) hcc
    rw [he]
    ring
  have hexp : (∫ s in t..H,η*C s*(C' s-C s/τ))=
      η/2*(C H^2-C t^2)-η/τ*(∫ s in t..H,C s^2) := by
    have he : (fun s ↦ η*C s*(C' s-C s/τ))=
        fun s ↦ η*(C s*C' s)-(η/τ)*C s^2 := by
      ext s
      ring
    rw [he,intervalIntegral.integral_sub (hcc.const_mul η) (hsq.const_mul (η/τ)),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hprim]
    ring
  rw [hexp]
  rfl

end
end MindFormal.ReceiptTiming
