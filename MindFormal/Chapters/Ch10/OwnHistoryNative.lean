import MindFormal.Chapters.Ch10.OwnHistoryNoise

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Exact LM1.1 terminal reads on the same complete own-noise history.
Every target and regulator below comes from the actual coupled response;
the terminal sign function is not a separately supplied history model. -/
namespace MindFormal.Logic
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def ownHistoryZ (E : StateExperiment Ω N n T Λ J) (i : Fin N) (ω : Ω) :
    C(HorizonTime (E.horizon:ℝ),ℝ) :=
  let D := (ownGlobal E ω).toFinite E.horizon
  nativeHistoryZ D D.coupledHistory i

def ownCompleteTarget (E : StateExperiment Ω N n T Λ J) (i : Fin N) (ω : Ω) (s : ℝ) : ℝ :=
  let D := (ownGlobal E ω).toFinite E.horizon
  D.scalarTarget D.coupledHistory i s

theorem own_history_activity (E : StateExperiment Ω N n T Λ J) (i : Fin N) (ω : Ω)
    (t : HorizonTime (E.horizon:ℝ)) :
    mindActivity ((ownGlobal E ω).state t) i = Real.exp (-E.mind.activity.ν*t)*
      (ownHistoryZ E i ω t+floorRegulator (ownHistoryZ E i ω) t) := by
  let S := E.own.data.toPhysicalNoiseData
  let D := (S.globalData ω).toFinite E.horizon
  have he := congrArg (fun p : C(HorizonTime (E.horizon:ℝ),ℝ) ↦ p t)
    (actualScalarPath_finite S E.horizon i ω)
  exact he.trans (native_history_activity D D.coupledHistory i t)

/-- The target and weighted innovation are jointly those of this own
history, including its returned inputs, pool, native focus and all writers. -/
theorem own_history_Z_formula (E : StateExperiment Ω N n T Λ J) (i : Fin N) :
    ∀ᵐ ω ∂E.ground.μ,∀ t : HorizonTime (E.horizon:ℝ),
      ownHistoryZ E i ω t = mindActivity (E.start.state ω).val i+
        E.mind.activity.ν*(∫ s in (0:ℝ)..(t:ℝ),
          Real.exp (E.mind.activity.ν*s)*ownCompleteTarget E i ω s)+
        ownWeightedActivity E i (t:ℝ).toNNReal ω := by
  filter_upwards [actual_activity_lift_integral E i] with ω hω t
  let S := E.own.data.toPhysicalNoiseData
  let D := (S.globalData ω).toFinite E.horizon
  have hz := native_history_Z_formula D D.coupledHistory i t
  change ownHistoryZ E i ω t = mindActivity (E.start.state ω).val i+
    E.mind.activity.ν*(∫ s in (0:ℝ)..(t:ℝ),
      Real.exp (E.mind.activity.ν*s)*ownCompleteTarget E i ω s)+
    ReflectedOU.lift E.horizon.coe_nonneg E.mind.activity.ν
      (actualScalarDriver S E.horizon i ω) t at hz
  rw [hω t] at hz
  exact hz

def ownTerminalMargin (E : StateExperiment Ω N n T Λ J) (i : Fin N) (alpha : ℝ)
    (t : HorizonTime (E.horizon:ℝ)) (ω : Ω) : ℝ :=
  ownHistoryZ E i ω t+floorRegulator (ownHistoryZ E i ω) t-
    alpha*Real.exp (E.mind.activity.ν*t)

/-- Exact identity, including equality at the terminal awareness bar. -/
theorem own_terminal_margin_identity (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (alpha : ℝ) (t : HorizonTime (E.horizon:ℝ)) (ω : Ω) :
    ownTerminalMargin E i alpha t ω =
      Real.exp (E.mind.activity.ν*t)*(mindActivity ((ownGlobal E ω).state t) i-alpha) := by
  have hi : Real.exp (E.mind.activity.ν*t)*Real.exp (-E.mind.activity.ν*t)=1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  rw [own_history_activity]
  dsimp only [ownTerminalMargin]
  rw [mul_sub,← mul_assoc,hi,one_mul]
  ring

theorem own_terminal_margin_measurable (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (alpha : ℝ) (t : HorizonTime (E.horizon:ℝ)) :
    Measurable (ownTerminalMargin E i alpha t) := by
  have he : ownTerminalMargin E i alpha t = fun ω ↦
      Real.exp (E.mind.activity.ν*t)*(mindActivity ((ownGlobal E ω).state t) i-alpha) :=
    funext (own_terminal_margin_identity E i alpha t)
  rw [he]
  exact measurable_const.mul
    ((frozen_coordinate_measurable E.own.data.toPhysicalNoiseData
      (.inr (.inl i)) t).sub_const alpha)

theorem own_terminal_event (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (alpha : ℝ) (t : HorizonTime (E.horizon:ℝ)) (ω : Ω) :
    alpha ≤ mindActivity ((ownGlobal E ω).state t) i ↔ 0 ≤ ownTerminalMargin E i alpha t ω := by
  rw [own_terminal_margin_identity]
  constructor
  · intro h
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h)
  · intro h
    have hp := Real.exp_pos (E.mind.activity.ν*t)
    nlinarith

/-- The native marginal probability is the pushforward of this same
joint history. No independent scalar target/noise distribution is substituted. -/
theorem own_terminal_probability (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (alpha : ℝ) (t : HorizonTime (E.horizon:ℝ)) :
    E.own.data.toPhysicalNoiseData.μ.real {ω | alpha ≤ mindActivity ((ownGlobal E ω).state t) i} =
      E.own.data.toPhysicalNoiseData.μ.real {ω | 0 ≤ ownTerminalMargin E i alpha t ω} := by
  congr 1
  ext ω
  exact own_terminal_event E i alpha t ω

end
end MindFormal.Logic
