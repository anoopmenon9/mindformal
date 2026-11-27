import MindFormal.Run.A695LogicPaper.ClockObserved
import MindFormal.Run.A674GeneralNoise.Geometry

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.ClockTransport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Physical time changes no boundary or state coordinate. Normal pushes
retain exactly their old support, signs, zero values and absent faces. -/
def normal (r : ObservedContinuation μ ℱ A N n V Λ J)
    (γ : ℝ≥0) (hγ : 0 < γ) (P : r.NormalPush) : (observed r γ hγ).NormalPush where
  range := P.range
  lower a t ω := P.lower a (γ*t) ω
  upper a t ω := P.upper a (γ*t) ω
  lower_adapted a t := P.lower_adapted a (γ*t)
  upper_adapted a t := P.upper_adapted a (γ*t)
  lower_continuous a ω := (P.lower_continuous a ω).comp (continuous_const.mul continuous_id)
  upper_continuous a ω := (P.upper_continuous a ω).comp (continuous_const.mul continuous_id)
  lower_monotone := P.lower_monotone.mono fun ω h a i s t hst ↦
    h a i (mul_le_mul_of_nonneg_left hst γ.2)
  upper_monotone := P.upper_monotone.mono fun ω h a i s t hst ↦
    h a i (mul_le_mul_of_nonneg_left hst γ.2)
  zero := by simpa only [mul_zero] using P.zero
  net := P.net.mono fun ω h a t ↦ h a (γ*t)
  physical_range := P.physical_range.mono fun ω h a t ↦ h a (γ*t)
  lower_absent := P.lower_absent.mono fun ω h a i hi t ↦ h a i hi (γ*t)
  upper_absent := P.upper_absent.mono fun ω h a i hi t ↦ h a i hi (γ*t)
  lower_support := by
    filter_upwards [P.lower_support] with ω h a i b hb s t hst hp
    apply h a i b hb (γ*s) (γ*t) (mul_le_mul_of_nonneg_left hst γ.2)
    intro v hv
    have hs : s ≤ v/γ := (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using hv.1)
    have ht : v/γ ≤ t := (div_le_iff₀ hγ).mpr (by simpa only [mul_comm] using hv.2)
    simpa only [observed,mul_div_cancel₀ _ hγ.ne'] using hp (v/γ) ⟨hs,ht⟩
  upper_support := by
    filter_upwards [P.upper_support] with ω h a i b hb s t hst hp
    apply h a i b hb (γ*s) (γ*t) (mul_le_mul_of_nonneg_left hst γ.2)
    intro v hv
    have hs : s ≤ v/γ := (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using hv.1)
    have ht : v/γ ≤ t := (div_le_iff₀ hγ).mpr (by simpa only [mul_comm] using hv.2)
    simpa only [observed,mul_div_cancel₀ _ hγ.ne'] using hp (v/γ) ⟨hs,ht⟩
  trace_zero := P.trace_zero.mono fun ω h a t i l ↦ h a (γ*t) i l

end
end MindFormal.A695LogicPaper.ClockTransport
