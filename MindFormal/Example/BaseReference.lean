import MindFormal.Example.BaseInstance
import MindFormal.Run.ScalarLoading
import MindFormal.Run.CoupledFrozenCorridor
import MindFormal.Run.LearningReference
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology BigOperators

/-- 02.12: the base drift is independent of the eventual positive noise
size. Its presence gradient is computed, and equals the derivative of zero. -/
def baseDrift : MindDriftData (Fin 1) 1 Unit Unit := (baseInstance 1).drift

/-- 02.12: a proved physical regularity certificate for the fixed base
drift, using its actual presence derivative. No coefficient premise is supplied. -/
theorem basePhysicalRegular : PhysicalCoefficientRegularity baseDrift := by
  exact canonicalPresence_regular_of_primitives (baseInstance 1).drift (base_regular 1)
    (base_admission 1 (by norm_num)).presence_derivative_lipschitz

/-- 02.20: finite coefficient constants calculated by the existing compact
box construction at input radius zero and full state radius one. -/
def baseK : ℝ := fullBoxLipschitz baseDrift basePhysicalRegular 0 1
def baseM : ℝ := fullBoxDriftBound baseDrift basePhysicalRegular 0 1

/-- 02.20: choose a strictly positive time AND loading from the proved
coefficient constants. This is an explicit expression, not a supplied smallness
or closure certificate. No stochastic path enters this deterministic choice. -/
def baseTime : ℝ := 1 / (100*(1+baseK+baseM)*Real.exp (2*baseK))

/-- 02.20, base witness arithmetic: the calculated horizon is positive,
at most 1/100, and both full frozen and continuing corridor expressions are
at most 1/50. There are no hypotheses; K and M are the verified coefficient
constants of the explicit base drift, including the complete II/III/D4 drift. -/
theorem base_time_bounds : 0 < baseTime ∧ baseTime ≤ 1/100 ∧
    2*(baseTime+baseK*baseTime+baseM*baseTime)*Real.exp (2*baseK*baseTime) ≤ 1/50 ∧
    2*(baseTime+baseK*baseTime)*Real.exp (2*baseK*baseTime) ≤ 1/50 := by
  have hk : 0 ≤ baseK := (fullBoxLipschitz baseDrift basePhysicalRegular 0 1).coe_nonneg
  have hm : 0 ≤ baseM := fullBoxDriftBound_nonneg _ _ le_rfl (by norm_num)
  have he : 1 ≤ Real.exp (2*baseK) := Real.one_le_exp (by positivity)
  have ha : 0 < 1+baseK+baseM := by linarith
  have hd : 0 < 100*(1+baseK+baseM)*Real.exp (2*baseK) := by positivity
  have ht : 0 < baseTime := one_div_pos.mpr hd
  have ht1 : baseTime ≤ 1/100 := by
    rw [baseTime,div_le_iff₀ hd]
    have hp := mul_le_mul (show (1 : ℝ) ≤ 1+baseK+baseM by linarith) he
      (by norm_num) (by positivity : 0 ≤ 1+baseK+baseM)
    nlinarith
  have hexp : Real.exp (2*baseK*baseTime) ≤ Real.exp (2*baseK) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcalc : 2*(baseTime+baseK*baseTime+baseM*baseTime)*Real.exp (2*baseK) = 1/50 := by
    unfold baseTime
    field_simp
    ring
  have hf : 2*(baseTime+baseK*baseTime+baseM*baseTime)*Real.exp (2*baseK*baseTime) ≤ 1/50 := by
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  refine ⟨ht,ht1,hf,?_⟩
  apply le_trans _ hf
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith

/-- 02.20: the positive real horizon as an NNReal, from proved arithmetic. -/
def baseHorizon : ℝ≥0 := ⟨baseTime,base_time_bounds.1.le⟩

/-- 02.12: the zero physical state has nonnegative activity and traces;
the signed relation and value coordinates are present and initially zero. -/
def baseZero : PhysicalState 1 1 Unit Unit :=
  ⟨0,⟨fun _ ↦ le_rfl,fun _ _ ↦ le_rfl⟩⟩

/-- 02.12, base witness equation: at zero input, zero focus and the zero
state, the COMPLETE assembled drift is zero. This checks I, both II writers,
III and D4, with all finite nonempty index bands retained. -/
theorem base_drift_zero : assembledDrift baseDrift 0 0 0 = 0 := by
  funext j
  rcases j with j | (j | (j | j)) <;>
    norm_num [baseDrift,baseInstance,EquationInstance.drift,assembledDrift,
      mindActivity,mindRelation,mindTrace,mindValue,assembledResidual,
      assembledInputs,normalizedTarget,rawInput,pool,oneContentDriftData]

/-- 02.20, verified reference helper: with any nonnegative horizon,
any finite coordinate type and any reflection mask, zero start/forcing/driver
give exactly the zero continuous reflected path. No solution premise is used. -/
theorem admitted_zero_reflection {H : ℝ} (hH : 0 ≤ H) {I : Type*} [Fintype I]
    (mask : I → Bool) : reflectedForcing hH mask (fun _ ↦ (0 : I → ℝ))
      intervalIntegrable_const 0 0 = 0 := by
  unfold reflectedForcing
  have hf : forcingInput hH (fun _ ↦ (0 : I → ℝ)) intervalIntegrable_const 0 0 = 0 := by
    ext t i
    simp [forcingInput,horizonPrimitive]
  rw [hf,productReflection_zero]

/-- 02.20: the base's zero frozen comparison is an actual verified
reference on the positive base horizon, with no assumed reference equation. -/
def baseFrozenReference : FrozenReference baseDrift baseHorizon where
  start := baseZero
  input := fun _ ↦ 0
  mode := fun _ ↦ 0
  input_measurable := measurable_const
  mode_measurable := measurable_const
  input_nonnegative := fun _ _ ↦ le_rfl
  mode_binary := fun _ _ _ ↦ by simp
  path := 0
  physical := fun _ ↦ baseZero.property
  integrable := by
    have hf : frozenForcing baseDrift baseHorizon.coe_nonneg (fun _ ↦ 0) (fun _ ↦ 0) 0 =
        fun _ ↦ 0 := by
      funext t
      change activityPart (assembledDrift baseDrift 0 0 0) = 0
      rw [base_drift_zero]
      ext j
      simp [activityPart]
    rw [hf]
    exact intervalIntegrable_const
  equation := by
    have hf : frozenForcing baseDrift baseHorizon.coe_nonneg (fun _ ↦ 0) (fun _ ↦ 0) 0 =
        fun _ ↦ 0 := by
      funext t
      change activityPart (assembledDrift baseDrift 0 0 0) = 0
      rw [base_drift_zero]
      ext j
      simp [activityPart]
    simp only [hf]
    exact admitted_zero_reflection baseHorizon.coe_nonneg mindFloor

/-- 02.20: the same zero comparison verifies the COMPLETE continuing
equation as well. Every field, including the integrated II/III/D4 equation,
is proved from the explicit zero start, input, focus and full drift. -/
def baseLearningReference : LearningReference baseDrift baseHorizon where
  start := baseZero
  input := fun _ ↦ 0
  mode := fun _ ↦ 0
  input_measurable := measurable_const
  mode_measurable := measurable_const
  input_nonnegative := fun _ _ ↦ le_rfl
  mode_binary := fun _ _ _ ↦ by simp
  path := 0
  physical := fun _ ↦ baseZero.property
  integrable := by
    have hf : learningForcing baseDrift baseHorizon.coe_nonneg (fun _ ↦ 0) (fun _ ↦ 0) 0 =
        fun _ ↦ 0 := funext (fun _ ↦ base_drift_zero)
    rw [hf]
    exact intervalIntegrable_const
  equation := by
    have hf : learningForcing baseDrift baseHorizon.coe_nonneg (fun _ ↦ 0) (fun _ ↦ 0) 0 =
        fun _ ↦ 0 := funext (fun _ ↦ base_drift_zero)
    simp only [hf]
    exact admitted_zero_reflection baseHorizon.coe_nonneg mindFloor

/-- 02.20, base witness probability arithmetic: its three unit source
excursion levels cost at most 2/17, hence strictly less than 1/4. This follows
from the calculated positive horizon at most 1/100 and exp(50)>=51;
it assumes no event probability, Brownian family or control certificate. -/
theorem base_source_failure : sourceExcursionFailure baseHorizon (fun _ : Fin 3 ↦ 1) ≤ 2/17 := by
  have ht := base_time_bounds.1
  have ht1 := base_time_bounds.2.1
  have hr : 50 ≤ 1/(2*baseTime) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have he50 : (51 : ℝ) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50 : ℝ)]
  have hx : Real.exp (-(1 : ℝ)/(2*baseTime)) ≤ 1/51 := by
    calc
      _ ≤ Real.exp (-50) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      _ = 1/Real.exp 50 := by rw [Real.exp_neg,one_div]
      _ ≤ 1/51 := one_div_le_one_div_of_le (by norm_num) he50
  have hn : baseHorizon ≠ 0 := by exact ne_of_gt (show 0 < baseHorizon from ht)
  simp only [sourceExcursionFailure,hn,ite_false,one_pow,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (3 : ℝ)*(2*Real.exp (-(1 : ℝ)/(2*baseTime))) ≤ 2/17
  linarith

end
end MindFormal
