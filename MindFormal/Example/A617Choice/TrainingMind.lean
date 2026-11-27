import MindFormal.Example.A617Choice.TrainingPrimitives
import MindFormal.Example.ContractPresentation.Primitives

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

structure Parameters (d : ℕ) where
  base : PageFamily.Parameters (d + 3)
  ε₀ : ℝ
  L : ℝ
  εF : ℝ
  εM : ℝ
  dp : ℝ
  η : ℝ
  γ : ℝ
  ε₀_pos : 0 < ε₀
  L_pos : 0 < L
  εF_pos : 0 < εF
  εM_pos : 0 < εM
  dp_pos : 0 < dp
  η_pos : 0 < η
  γ_pos : 0 < γ

def primaryPort (d : ℕ) (b : Fin 2) : Fin (d + 3) :=
  if b = 0 then ⟨d, by omega⟩ else ⟨d + 1, by omega⟩

def primarySet (d : ℕ) : Finset (Fin (d + 3)) :=
  {primaryPort d 0, primaryPort d 1}

theorem primary_mem (d : ℕ) (b : Fin 2) : primaryPort d b ∈ primarySet d := by
  fin_cases b <;> simp [primarySet]

def delivery {d : ℕ} (P : Parameters d) :
    ({i : Fin (d + 3) // i ∈ primarySet d} → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun b ↦ (1 / P.dp) • ContinuousLinearMap.proj
    ⟨primaryPort d b, primary_mem d b⟩

def fullDelivery {d : ℕ} (P : Parameters d) :
    (Fin (d + 3) → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (delivery P).comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.val)

/-- Literal RT1.8 family: exactly two primary ports, option-only outputs,
linear D4 presence, zero residue, two unequal positive rates and all original
positive independent nontrace rows. No state, event or acquired bank is data. -/
def mind {d : ℕ} (P : Parameters d) :
    EquationInstance (d + 3) 2 Unit Unit (PageFamily.Coord (d + 3)) where
  activity := P.base.activity
  transform := positivePartTransform
  β := P.base.β
  η := fun b ↦ if b = 0 then P.η else 2 * P.η
  τ := fun _ ↦ 1
  rate := fun _ ↦ P.base.rate
  sensed := Finset.univ
  primary := primarySet d
  drive := drive P.ε₀ P.L P.εF
  residue := fun _ ↦ 0
  presence := PageFamily.presence false
  delivery := delivery P
  response := id
  gain := gain P.base.m P.εM
  reads := {
    attention := ContractPresentation.read 0
    output := ContractPresentation.read P.γ
    outputs := fun i ↦ decide (i.val < d)
    awarenessBar := 0
    attentionBar := 0
    actionBar := P.base.action }
  pause := P.base.pause
  amplitude := fun _ ↦ PageFamily.matrix P.base.s

def constantNoise {d : ℕ} (P : Parameters d) : ConstantInstanceNoise (mind P) :=
  ⟨PageFamily.matrix P.base.s, fun _ ↦ rfl⟩

theorem regular {d : ℕ} (P : Parameters d) :
    PresenceIndependentRegularity (mind P).drift := by
  let D := fullDelivery P
  have h₀ := P.ε₀_pos
  have hL := P.L_pos
  have hF := P.εF_pos
  have hM := P.εM_pos
  have hm := P.base.m_pos
  refine {
    transform := oneContent_primitives_lipschitz.1.locallyLipschitz
    drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz
      (drive_branch_regular P.ε₀ P.L P.εF q) _
    residue := lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const 0) _
    presence := fun _ _ ↦ ⟨1, (PageFamily.presence_lipschitz false).mono inter_subset_left⟩
    reward := lipschitzOnBalls_of_locallyLipschitz
      D.lipschitzWith.locallyLipschitz _
    response := LipschitzWith.id.locallyLipschitz
    gain := gain_regular P.base.m P.εM
    beta_nonnegative := P.base.β_pos.le
    beta_le_one := P.base.β_lt_one.le
    drive_growth := ?_
    reward_growth := primitiveGrowth_of_lipschitz D.lipschitzWith _
    response_growth := ⟨1, by norm_num, fun z ↦ by change ‖z‖ ≤ 1 * (1 + ‖z‖); simp⟩
    gain_bound := ⟨P.base.m * (1 + P.εM), by positivity, ?_⟩ }
  · refine ⟨P.ε₀ + P.L + P.εF, by positivity, fun u hu q hq v ↦ ?_⟩
    have hh := drive_bounds (ε₀ := P.ε₀) P.L_pos.le P.εF_pos.le hu hq v
    change |drive P.ε₀ P.L P.εF u q v| ≤ _
    rw [abs_of_nonneg (le_trans (by positivity) hh.1)]
    have hn := norm_nonneg v
    have hcoeff : 0 ≤ P.ε₀ + P.L + P.εF := by positivity
    have hrest := mul_nonneg hcoeff hn
    have hcross := mul_nonneg P.εF_pos.le hu
    nlinarith
  · intro z hz
    have hh := gain_bounds P.base.m_pos P.εM_pos.le z hz
    change |gain P.base.m P.εM z| ≤ _
    rw [abs_of_pos (P.base.m_pos.trans_le hh.1)]
    exact hh.2

theorem admission {d : ℕ} (P : Parameters d) : InstanceAdmission (mind P) := by
  let D := delivery P
  have h₀ := P.ε₀_pos
  have hL := P.L_pos
  have hF := P.εF_pos
  have hη := P.η_pos
  have hdp := P.dp_pos
  have hbase := PageFamily.admission { P.base with saturated := false }
  refine {
    value_dimension := by norm_num
    horizon_positive := fun _ ↦ by norm_num [mind]
    horizon_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    rate_positive := fun _ ↦ P.base.rate_pos
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := fun b ↦ by dsimp [mind]; split_ifs <;> positivity
    binding_positive := P.base.β_pos
    binding_lt_one := P.base.β_lt_one
    awareness_nonnegative := by norm_num [mind]
    pause_positive := P.base.pause_pos
    primary_sensed := fun _ _ ↦ Finset.mem_univ _
    regular := regular P
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz
      (drive_joint_regular P.ε₀ P.L P.εF) _
    presence_differentiable := hbase.presence_differentiable
    presence_derivative_lipschitz := hbase.presence_derivative_lipschitz
    transform_bounded_lipschitz := hbase.transform_bounded_lipschitz
    response_bounded_lipschitz := hbase.response_bounded_lipschitz
    attention_bounded_lipschitz := fun _ _ ↦
      ⟨_, (ContractPresentation.read_lipschitz 0).lipschitzOnWith⟩
    output_bounded_lipschitz := fun _ _ ↦
      ⟨_, (ContractPresentation.read_lipschitz P.γ).lipschitzOnWith⟩
    transform_growth := hbase.transform_growth
    residue_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const 0) _
    presence_growth := hbase.presence_growth
    delivery_lipschitz := lipschitzOnBalls_of_locallyLipschitz
      D.lipschitzWith.locallyLipschitz _
    delivery_growth := primitiveGrowth_of_lipschitz D.lipschitzWith _
    attention_lipschitz := (ContractPresentation.read_lipschitz 0).locallyLipschitz
    output_lipschitz := (ContractPresentation.read_lipschitz P.γ).locallyLipschitz
    attention_growth := ContractPresentation.read_growth 0
    output_growth := ContractPresentation.read_growth P.γ
    drive_nonnegative := fun u hu q hq v ↦
      le_trans (by positivity) (drive_bounds (ε₀ := P.ε₀) P.L_pos.le P.εF_pos.le hu hq v).1
    drive_input_monotone := fun q _ v _ _ _ _ huw ↦
      drive_input_monotone P.ε₀_pos.le P.L_pos.le P.εF q v huw
    drive_attended := ?_
    drive_magnitude_monotone := fun u hu q _ v w h ↦
      drive_magnitude_monotone hu P.ε₀ P.L P.εF q v w h
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [mind, drive]
    presence_nonnegative := hbase.presence_nonnegative
    presence_monotone := hbase.presence_monotone
    presence_zero := hbase.presence_zero
    gain_positive := fun z hz ↦
      P.base.m_pos.trans_le (gain_bounds P.base.m_pos P.εM_pos.le z hz).1
    gain_monotone := gain_monotone P.base.m_pos.le P.εM_pos.le
    delivery_nonnegative := ?_
    delivery_zero := D.map_zero
    response_zero := rfl
    response_monotone := hbase.response_monotone
    attention_activity_monotone := ContractPresentation.read_activity 0
    attention_value_monotone := ContractPresentation.read_value (by norm_num)
    output_activity_monotone := ContractPresentation.read_activity P.γ
    output_value_monotone := ContractPresentation.read_value P.γ_pos.le
    amplitude_lipschitz := hbase.amplitude_lipschitz
    amplitude_growth := hbase.amplitude_growth
    activity_amplitude_bounded := hbase.activity_amplitude_bounded
    activity_noise_present := hbase.activity_noise_present
    relation_noise_present := hbase.relation_noise_present
    value_noise_present := hbase.value_noise_present
    trace_noise_zero := hbase.trace_noise_zero }
  · intro u hu v
    have hh := drive_focus P.ε₀ P.L P.εF u v
    change drive P.ε₀ P.L P.εF u 0 v < drive P.ε₀ P.L P.εF u 1 v
    linarith [P.εF_pos]
  · intro u hu q hq v b t
    refine ⟨u * (P.ε₀ + P.L) + P.εF, fun r ↦ ?_⟩
    have hall (w : Values) : |drive P.ε₀ P.L P.εF u q w| ≤ u * (P.ε₀ + P.L) + P.εF := by
      have hh := drive_bounds (ε₀ := P.ε₀) P.L_pos.le P.εF_pos.le hu hq w
      exact abs_le.mpr ⟨by nlinarith [hh.1, mul_nonneg hu P.ε₀_pos.le], hh.2⟩
    exact hall _
  · intro u hu b
    change 0 ≤ (1 / P.dp) * u ⟨primaryPort d b, primary_mem d b⟩
    exact mul_nonneg (by positivity) (hu _)

theorem rates_differ {d : ℕ} (P : Parameters d) : (mind P).η 0 ≠ (mind P).η 1 := by
  norm_num [mind]
  linarith [P.η_pos]

theorem gain_not_constant {d : ℕ} (P : Parameters d) :
    (mind P).gain 0 < (mind P).gain (fun _ _ ↦ 1) :=
  gain_nonconstant P.base.m_pos P.εM_pos

end
end MindFormal.A617Choice.TrainingFamily
