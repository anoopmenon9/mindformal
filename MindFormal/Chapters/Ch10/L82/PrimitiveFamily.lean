import MindFormal.Chapters.Ch10.L82.PrimitiveCoefficients

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Admission of CR0.2's ordinary computational coefficients. The finite
local command repertoire and its literal paper world are not fields here.
The primitive linear delivery remains data; the source's particular
payment-port delivery is constructed separately. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq

structure ComputationalParameters (N : ℕ) where
  size : 4 ≤ N
  ν : ℝ
  χ : ℝ
  c : ℝ
  σ : ℝ
  ν_lower : 20 ≤ ν
  χ_pos : 0<χ
  c_pos : 0<c
  σ_pos : 0<σ
  κ : (Fin N → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)
  κ_nonnegative : ∀ u,0 ≤ u → 0 ≤ κ u

variable {N : ℕ}

def ComputationalParameters.base (P : ComputationalParameters N) : PageFamily.Parameters N where
  activity := {
    ν := P.ν
    σ := 1
    g := activityFloor N
    ν_pos := by linarith [P.ν_lower]
    σ_pos := by norm_num
    g_pos := by
      unfold activityFloor
      have hN : (0:ℝ)<N := by exact_mod_cast (by have := P.size; omega : 0<N)
      positivity
    g_lt_one := by
      have hN : (4:ℝ) ≤ N := by exact_mod_cast P.size
      linarith [floor_upper hN] }
  a := P.χ
  m := 1
  s := P.σ
  rate := 1
  β := 1/2
  awareness := 1/5
  attention := 1/4
  action := 3/10
  pause := fun attention ↦ if attention then 1/10 else 1
  outputs := fun _ ↦ true
  saturated := true
  κ := P.κ
  a_pos := P.χ_pos
  m_pos := by norm_num
  s_pos := P.σ_pos
  rate_pos := by norm_num
  β_pos := by norm_num
  β_lt_one := by norm_num
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := by norm_num
  pause_pos := fun c ↦ by cases c <;> norm_num
  κ_nonnegative := P.κ_nonnegative

def ComputationalParameters.mind (P : ComputationalParameters N) :
    EquationInstance N 2 Unit Unit (PageFamily.Coord N) :=
  { PageFamily.mind P.base with
    drive := computationalDrive N P.χ
    presence := computationalPresence P.c }

theorem computational_regular (P : ComputationalParameters N) :
    PresenceIndependentRegularity P.mind.drift := by
  have h := PageFamily.regular P.base
  exact {
    transform := h.transform
    drive := fun q _ ↦ computational_drive_branch_regular N P.χ q
    residue := h.residue
    presence := computational_presence_regular P.c
    reward := h.reward
    response := h.response
    gain := h.gain
    beta_nonnegative := h.beta_nonnegative
    beta_le_one := h.beta_le_one
    drive_growth := computational_drive_growth N P.χ_pos.le
    reward_growth := h.reward_growth
    response_growth := h.response_growth
    gain_bound := h.gain_bound }

/-- Every admission field is proved from the displayed primitive
formulas and parameter signs. No continuation, reference, target tube,
state bound or native event is assumed as an admission field. -/
theorem computational_admission (P : ComputationalParameters N) : InstanceAdmission P.mind := by
  have h := PageFamily.admission P.base
  refine {
    value_dimension := h.value_dimension
    horizon_positive := h.horizon_positive
    horizon_distinct := h.horizon_distinct
    rate_positive := h.rate_positive
    rate_distinct := h.rate_distinct
    learning_positive := h.learning_positive
    binding_positive := h.binding_positive
    binding_lt_one := h.binding_lt_one
    awareness_nonnegative := h.awareness_nonnegative
    pause_positive := h.pause_positive
    primary_sensed := h.primary_sensed
    regular := computational_regular P
    drive_bounded_lipschitz := computational_drive_regular N P.χ
    presence_differentiable := computational_presence_differentiable P.c
    presence_derivative_lipschitz := computational_presence_derivative_regular P.c
    transform_bounded_lipschitz := h.transform_bounded_lipschitz
    response_bounded_lipschitz := h.response_bounded_lipschitz
    attention_bounded_lipschitz := h.attention_bounded_lipschitz
    output_bounded_lipschitz := h.output_bounded_lipschitz
    transform_growth := h.transform_growth
    residue_growth := h.residue_growth
    presence_growth := computational_presence_growth P.c
    delivery_lipschitz := h.delivery_lipschitz
    delivery_growth := h.delivery_growth
    attention_lipschitz := h.attention_lipschitz
    output_lipschitz := h.output_lipschitz
    attention_growth := h.attention_growth
    output_growth := h.output_growth
    drive_nonnegative := fun u hu q hq v ↦
      computational_drive_nonnegative N P.χ_pos.le hu hq v
    drive_input_monotone := fun q _ v ↦ computational_drive_input_monotone N P.χ_pos.le q v
    drive_attended := fun u _ v ↦ computational_drive_attended N P.χ_pos u v
    drive_magnitude_monotone := fun u hu q _ v w hvw ↦
      computational_drive_magnitude N P.χ_pos.le hu q v w hvw
    drive_magnitude_bounded := ?_
    drive_zero := computational_drive_zero N P.χ
    presence_nonnegative := fun r hr ↦ (computational_presence_bounds P.c_pos r hr).1
    presence_monotone := computational_presence_monotone P.c_pos.le
    presence_zero := computational_presence_zero P.c
    gain_positive := h.gain_positive
    gain_monotone := h.gain_monotone
    delivery_nonnegative := h.delivery_nonnegative
    delivery_zero := h.delivery_zero
    response_zero := h.response_zero
    response_monotone := h.response_monotone
    attention_activity_monotone := h.attention_activity_monotone
    attention_value_monotone := h.attention_value_monotone
    output_activity_monotone := h.output_activity_monotone
    output_value_monotone := h.output_value_monotone
    amplitude_lipschitz := h.amplitude_lipschitz
    amplitude_growth := h.amplitude_growth
    activity_amplitude_bounded := h.activity_amplitude_bounded
    activity_noise_present := h.activity_noise_present
    relation_noise_present := h.relation_noise_present
    value_noise_present := h.value_noise_present
    trace_noise_zero := h.trace_noise_zero }
  intro u hu q hq v b t
  refine ⟨sensoryGain N*u+3*P.χ,fun r ↦ ?_⟩
  change |computationalDrive N P.χ u q _| ≤ _
  rw [abs_of_nonneg (computational_drive_nonnegative N P.χ_pos.le hu hq _)]
  exact (computational_drive_bounds N P.χ_pos.le hu hq _).2

theorem computational_rates (P : ComputationalParameters N) :
    P.mind.η 0=1 ∧ P.mind.η 1=2 := by norm_num [ComputationalParameters.mind,PageFamily.mind]

theorem computational_gain_bounds (P : ComputationalParameters N)
    (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) : 1 ≤ P.mind.gain z ∧ P.mind.gain z<2 := by
  change 1 ≤ PageFamily.gain 1 z ∧ PageFamily.gain 1 z<2
  simpa only [mul_one] using (PageFamily.gain_bounds (by norm_num : (0:ℝ)<1) z hz)

theorem computational_positive_rows (P : ComputationalParameters N)
    (z : InstanceArguments N 2 Unit Unit) :
    (∀ i,0<P.mind.amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
    (∀ i j,0<P.mind.amplitude z (.inl (i,j)) (.inl (i,j))) ∧
    (∀ i b t,0<P.mind.amplitude z (.inr (.inr (.inl (i,b,t))))
      (.inr (.inr (.inl (i,b,t))))) := PageFamily.noise_positive P.base z

def computational_constant_noise (P : ComputationalParameters N) :
    ConstantInstanceNoise P.mind := ⟨PageFamily.matrix P.σ,fun _ ↦ rfl⟩

end
end MindFormal.Logic.L82.Paper
