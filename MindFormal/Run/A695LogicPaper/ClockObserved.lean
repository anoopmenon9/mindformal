import MindFormal.Run.A695LogicPaper.ClockAdmission
import MindFormal.Run.GroupsWorld.CompleteNative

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

/-- The complete actual process on its original ground, with physical
time changed in every component. Entering releases and still-active pulses
are divided by the same rate as subsequent native pauses. -/
def observed (r : ObservedContinuation μ ℱ A N n V Λ J) (γ : ℝ≥0) (hγ : 0 < γ) :
    ObservedContinuation μ (PhysicalClock.filtration ℱ γ) A N n V Λ J where
  member a := rescale (r.member a) γ hγ
  pause_positive a c := div_pos (r.pause_positive a c) hγ
  release a ω c := r.release a ω c/γ
  release_measurable a := by
    have hr := r.release_measurable a
    change Measurable[ℱ (γ*0)] (fun ω c ↦ r.release a ω c/γ)
    rw [mul_zero]
    let : MeasurableSpace Ω := ℱ 0
    exact Measurable.of_eval fun c ↦ ((measurable_pi_apply c).comp
      hr).div_const γ
  pulseRemaining a ω i := r.pulseRemaining a ω i/γ
  pulse_measurable a := by
    have hp := r.pulse_measurable a
    change Measurable[ℱ (γ*0)] (fun ω i ↦ r.pulseRemaining a ω i/γ)
    rw [mul_zero]
    let : MeasurableSpace Ω := ℱ 0
    exact Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp
      hp).div_const γ
  path a t ω := r.path a (γ*t) ω
  adapted a t := r.adapted a (γ*t)
  continuous a ω := (r.continuous a ω).comp (continuous_const.mul continuous_id)
  physical := r.physical.mono fun ω h a t ↦ h a (γ*t)
  push a t ω := r.push a (γ*t) ω
  push_adapted a t := r.push_adapted a (γ*t)
  push_continuous a ω := (r.push_continuous a ω).comp (continuous_const.mul continuous_id)
  input t ω := r.input (γ*t) ω
  input_progressive := by
    intro T
    have hu := r.input_progressive (γ*T)
    let F : Iic T × Ω → Iic (γ*T) × Ω :=
      fun p ↦ (⟨γ*p.1,mul_le_mul_of_nonneg_left p.1.property γ.2⟩,p.2)
    let : MeasurableSpace Ω := ℱ (γ*T)
    have hF : Measurable F := by
      exact (((measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).subtype_mk).prodMk
        measurable_snd)
    exact hu.comp_measurable hF
  input_locallyBounded := r.input_locallyBounded.mono fun ω h H ↦ by
    obtain ⟨U,hU⟩ := h (γ*H)
    exact ⟨U,fun t ht ↦ hU (γ*t) (mul_le_mul_of_nonneg_left ht γ.2)⟩
  input_nonnegative t ω := r.input_nonnegative (γ*t) ω
  input_sensed t ω a i := r.input_sensed (γ*t) ω a i

end
end MindFormal.A695LogicPaper.ClockTransport
