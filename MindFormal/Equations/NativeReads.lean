import Mathlib.Topology.MetricSpace.Pseudo.Defs
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

/-- 02.12: the physical domain of the two native reads: nonnegative
activity and signed value coordinates. No negative-activity extension is assumed. -/
abbrev NativeReadState (n : ℕ) (T : Type*) :=
  {z : ℝ × (Fin n → T → ℝ) // 0 ≤ z.1}

/-- 02.12: actual IV/V read data and thresholds; masks allow an empty
action domain. Continuity is required only on the physical read domain. -/
structure PhysicalNativeReads (N n : ℕ) (T : Type*) where
  attention : C(NativeReadState n T, ℝ)
  output : C(NativeReadState n T, ℝ)
  outputs : Fin N → Bool
  awarenessBar : ℝ
  attentionBar : ℝ
  actionBar : ℝ

end
end MindFormal
