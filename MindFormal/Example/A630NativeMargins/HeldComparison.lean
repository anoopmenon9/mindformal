import MindFormal.Example.A630NativeMargins.Field
import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins.Learning
noncomputable section
open Set MeasureTheory

/-- The held comparison target is evaluated from the complete pool at
the stated initial relation, value, trace and activity, in both families. -/
theorem held_target (γ ε : ℝ) (negative : Bool) :
    normalizedTarget (mind γ ε).activity.σ (mind γ ε).activity.g
      (assembledInputs (mind γ ε).drift (fun _ ↦ input negative) 0
        (start negative).val) 0 = 1 / 4 := by
  have hh := congrFun (field_eq γ ε negative (start negative).val
    (by norm_num [start, mindTrace])
    (by rw [initial_raw]; norm_num)) (.inr (.inl 0))
  rw [initial_smoothField] at hh
  change (1 : ℝ) * (normalizedTarget (mind γ ε).activity.σ (mind γ ε).activity.g
    (assembledInputs (mind γ ε).drift (fun _ ↦ input negative) 0
      (start negative).val) 0 - 1 / 4) = 0 at hh
  linarith

theorem held_activity (t : ℝ) : expConv 1 (1 / 4) (fun _ ↦ 1 / 4) t = 1 / 4 := by
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  have hk := expKernel_integral (ν := 1) zero_lt_one t
  simp only [one_mul] at hk
  rw [one_mul, hk]
  ring

end
end MindFormal.A630NativeMargins.Learning
