import MindFormal.Example.LearnedInstance
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology BigOperators

/-- 02.20, 05.26: the taught self-link, initially zero. Both terms of
Equation II give w'=5/32-3w/16 along the complete trajectory below. -/
def learnedLink (t : ℝ) : ℝ := (5/6) * (1 - Real.exp (-(3/16)*t))

/-- 02.20, 05.26: a predetermined teaching input, compensating the
reference's own changing recurrent input. It is a function of time alone. -/
def learnedInput (t : ℝ) : Fin 1 → ℝ := fun _ ↦ 1 - learnedLink t / 4

/-- 02.20, 05.26: full state, with activity and trace 1/4, value zero
and changing self-link. Constancy of activity will be proved from I, not imposed
on the noisy learner. All four coordinate bands are present. -/
def learnedState (t : ℝ) : MindState (Fin 1) 1 Unit Unit :=
  Sum.elim (fun _ ↦ learnedLink t)
    (Sum.elim (fun _ ↦ 1/4) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1/4)))

/-- 02.20: the complete velocity has the nonzero Equation II coordinate;
I, III and D4 have zero drift on this particular full solution. -/
def learnedVelocity (t : ℝ) : MindState (Fin 1) 1 Unit Unit :=
  Sum.elim (fun _ ↦ (5/32) * Real.exp (-(3/16)*t)) (fun _ ↦ 0)

/-- 02.20: the full closed-form state is differentiable with its stated
velocity at every real time; no equation or path hypothesis is supplied. -/
theorem learned_state_derivative (t : ℝ) : HasDerivAt learnedState (learnedVelocity t) t := by
  apply hasDerivAt_pi.mpr
  intro j
  rcases j with j | (j | (j | j))
  · change HasDerivAt learnedLink ((5/32) * Real.exp (-(3/16)*t)) t
    have h := ((((hasDerivAt_id t).const_mul (-(3/16 : ℝ))).exp).const_sub 1).const_mul (5/6)
    convert h using 1
    · rfl
    · dsimp; ring
  · exact hasDerivAt_const t _
  · exact hasDerivAt_const t _
  · exact hasDerivAt_const t _

/-- 02.20: continuity of the full changing path, obtained from its
explicit derivative; this includes the signed learned relation coordinate. -/
theorem learned_state_continuous : Continuous learnedState := by
  exact continuous_iff_continuousAt.mpr (fun t ↦ (learned_state_derivative t).continuousAt)

/-- 02.20: on nonnegative time the learned link lies in [0,5/6],
the predetermined teaching input in [19/24,1], and the state norm at most one.
The sole premise is nonnegative time; no supplied solution bound occurs. -/
theorem learned_bounds (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ learnedLink t ∧ learnedLink t ≤ 5/6 ∧
    (∀ i, (19/24 : ℝ) ≤ learnedInput t i ∧ learnedInput t i ≤ 1) ∧
    ‖learnedState t‖ ≤ 1 := by
  have he : Real.exp (-(3/16)*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp := Real.exp_pos (-(3/16)*t)
  have hw : 0 ≤ learnedLink t ∧ learnedLink t ≤ 5/6 := by
    unfold learnedLink
    constructor <;> nlinarith
  refine ⟨hw.1, hw.2, fun _ ↦ ?_, ?_⟩
  · unfold learnedInput
    constructor <;> linarith
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro j
    rcases j with j | (j | (j | j)) <;>
      simp only [learnedState, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs]
    · rw [abs_of_nonneg hw.1]; linarith
    · norm_num
    · norm_num
    · norm_num

/-- 02.12: the stated world input is nonnegative even at negative
times; the positive exponential gives a strict lower bound of 19/24. -/
theorem learned_input_nonnegative (t : ℝ) : 0 ≤ learnedInput t := by
  intro i
  dsimp [learnedInput, learnedLink]
  have := Real.exp_pos (-(3/16)*t)
  linarith

/-- 02.20: I's complete transformed input is exactly one along the
explicit path, including the changing self-relation; no recurrent term is omitted. -/
theorem learned_inputs (t : ℝ) :
    assembledInputs learnedDrift (learnedInput t) 0 (learnedState t) = fun _ ↦ 1 := by
  funext i
  simp only [assembledInputs, rawInput, learnedDrift, learnedInstance, baseInstance,
    EquationInstance.drift, oneContentDriftData, learnedInput,
    mindRelation, mindActivity, learnedState, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, add_zero, Fintype.sum_unique]
  have h : 1 - learnedLink t / 4 + learnedLink t * (1/4) = 1 := by ring
  rw [h]
  norm_num

/-- 02.20, 05.26: the explicit velocity is the COMPLETE assembled
I/II/III/D4 drift for the stated input and zero focus. Both II terms remain,
including the prediction through the learned self-link and its binding correction. -/
theorem learned_drift (t : ℝ) :
    assembledDrift learnedDrift (learnedInput t) 0 (learnedState t) = learnedVelocity t := by
  have hi := learned_inputs t
  funext j
  rcases j with j | (j | (j | j))
  · simp [assembledDrift, learnedDrift, learnedInstance, baseInstance, EquationInstance.drift,
      mindTrace, mindActivity, mindRelation, learnedState, learnedVelocity, learnedInput,
      learnedLink]
    ring
  · simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hi]
    norm_num [learnedDrift, learnedInstance, baseInstance, EquationInstance.drift,
      oneContentDriftData, normalizedTarget, pool, mindActivity, learnedState, learnedVelocity]
  · simp [assembledDrift, learnedDrift, learnedInstance, baseInstance, EquationInstance.drift,
      mindTrace, mindActivity, mindValue, learnedState, learnedVelocity, assembledResidual]
  · simp [assembledDrift, learnedDrift, learnedInstance, baseInstance, EquationInstance.drift,
      mindTrace, mindActivity, learnedState, learnedVelocity]

/-- 02.20: the deterministic starting state has zero taught link and
value, and activity and trace 1/4; its physical inequalities are proved. -/
def learnedStart : PhysicalState 1 1 Unit Unit :=
  ⟨learnedState 0, by constructor <;> intros <;> norm_num [mindActivity, mindTrace, learnedState]⟩

/-- 02.20: the reference horizon is one unit of time, independently of
all Brownian realizations and of the eventual positive noise loading. -/
def learnedHorizon : ℝ≥0 := 1

/-- 02.20: the closed-form path restricted to the unit horizon. -/
def learnedPath : C(HorizonTime (learnedHorizon : ℝ), MindState (Fin 1) 1 Unit Unit) :=
  ⟨fun t ↦ learnedState t, learned_state_continuous.comp continuous_subtype_val⟩

/-- 02.20: on the teaching interval the complete forcing along the
restricted path equals the explicit velocity. The premise only locates the time. -/
theorem learned_forcing (t : ℝ) (ht : t ∈ Icc 0 (learnedHorizon : ℝ)) :
    learningForcing learnedDrift learnedHorizon.coe_nonneg learnedInput (fun _ ↦ 0)
      learnedPath t = learnedVelocity t := by
  unfold learningForcing
  rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ht]
  exact learned_drift t

/-- 02.20: integrability of every reference drift coordinate follows
from equality to the continuous closed-form velocity on the horizon. -/
theorem learned_integrable : IntervalIntegrable
    (learningForcing learnedDrift learnedHorizon.coe_nonneg learnedInput (fun _ ↦ 0) learnedPath)
      volume 0 (learnedHorizon : ℝ) := by
  have hc : Continuous learnedVelocity := by
    apply continuous_pi
    intro j
    rcases j with j | j <;> dsimp [learnedVelocity] <;> fun_prop
  apply (hc.intervalIntegrable 0 (learnedHorizon : ℝ)).congr
  intro t ht
  rw [uIoc_of_le learnedHorizon.coe_nonneg] at ht
  exact (learned_forcing t ⟨ht.1.le, ht.2⟩).symm

/-- 02.20: integrating the full forcing from the plain start yields
the stated nonconstant path. This is an exact fundamental-theorem calculation. -/
theorem learned_free_path : forcingInput learnedHorizon.coe_nonneg
    (learningForcing learnedDrift learnedHorizon.coe_nonneg learnedInput (fun _ ↦ 0) learnedPath)
      learned_integrable learnedStart.val 0 = learnedPath := by
  ext t j
  have hc : Continuous learnedVelocity := by
    apply continuous_pi
    intro k
    rcases k with k | k <;> dsimp [learnedVelocity] <;> fun_prop
  have he : (∫ s in (0:ℝ)..t, learningForcing learnedDrift learnedHorizon.coe_nonneg
      learnedInput (fun _ ↦ 0) learnedPath s) = ∫ s in (0:ℝ)..t, learnedVelocity s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    exact learned_forcing s ⟨hs.1, hs.2.trans t.property.2⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0:ℝ) t) ↦ learned_state_derivative s)
    (hc.intervalIntegrable 0 t)
  change (learnedState 0 + (∫ s in (0:ℝ)..t, learningForcing learnedDrift
    learnedHorizon.coe_nonneg learnedInput (fun _ ↦ 0) learnedPath s) + 0) j = learnedState t j
  rw [he, hi]
  simp

/-- 02.20: the activity-floor map fixes this path because its activity
is 1/4 throughout. No reflecting push is silently discarded on another path. -/
theorem learned_reflection : productReflection mindFloor learnedPath = learnedPath := by
  ext t j
  rcases j with j | (i | (j | j))
  · rfl
  · have hz : floorRegulator (pathCoordinate learnedPath (.inr (.inl i))) t = 0 := by
      apply le_antisymm
      · apply floorRegulator_le _ _ le_rfl
        intro s _
        change -(1/4 : ℝ) ≤ 0
        norm_num
      · exact (floorReflection_nonnegative _ _).1
    change (1/4 : ℝ) + floorRegulator (pathCoordinate learnedPath (.inr (.inl i))) t = 1/4
    rw [hz, add_zero]
  · rfl
  · rfl

/-- 02.20, 05.26: a computed nonconstant learning reference, with every
equation, physical condition and integrability field proved from the instance,
start, horizon and predetermined teaching input. No reference is a premise. -/
def learnedReference : LearningReference learnedDrift learnedHorizon where
  start := learnedStart
  input := learnedInput
  mode := fun _ ↦ 0
  input_measurable := by unfold learnedInput learnedLink; fun_prop
  mode_measurable := measurable_const
  input_nonnegative := fun t _ ↦ learned_input_nonnegative t
  mode_binary := fun _ _ _ ↦ by simp
  path := learnedPath
  physical := fun _ ↦ by constructor <;> intros <;> norm_num [mindActivity, mindTrace,
    learnedPath, learnedState]
  integrable := learned_integrable
  equation := by rw [reflectedForcing, learned_free_path, learned_reflection]

/-- 02.20, 05.26: the taught link starts at zero and is at least 5/38
at the unit endpoint, hence changes strictly. The bound uses exp(3/16)>=19/16. -/
theorem learned_link_acquired : learnedLink 0 = 0 ∧ (5/38 : ℝ) ≤ learnedLink 1 := by
  constructor
  · simp [learnedLink]
  · have he := Real.add_one_le_exp (3/16 : ℝ)
    have hi : Real.exp (-(3/16 : ℝ)) ≤ 16/19 := by
      have hm : Real.exp (3/16 : ℝ) * Real.exp (-(3/16 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [mul_le_mul_of_nonneg_right he (Real.exp_pos (-(3/16 : ℝ))).le]
    dsimp [learnedLink]
    rw [mul_one]
    nlinarith

end
end MindFormal
