import MindFormal.Equations.RationalMind
import MindFormal.Example.PageFunctions
import MindFormal.Run.SupportRecords
import MindFormal.Equations.NativeCompletion
import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false
set_option linter.style.whitespace false

/-! 19.32: the source's constant-read obstruction, built as admitted data.
No experiment, world or stochastic path is constructed. -/
namespace MindFormal.ConstantReadout
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def data : RationalMind 2 2 Unit Unit Unit where
  horizons := [()]
  rates := [()]
  ν := 1
  σ := 1
  g := 1 / 4
  β := 1 / 2
  η := fun b ↦ if b = 0 then 1 else 2
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1
  residue := fun _ ↦ 1
  presence := fun _ ↦ 1
  delivery := fun b i ↦ if b = i then 1 else 0
  response := fun b c ↦ if b = c then 1 else 0
  gainFloor := 1
  gainWeight := fun _ _ ↦ 1 / 4
  gainCap := 1
  sensed := Finset.univ
  primary := Finset.univ
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 0
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 0
  attentionBar := 0
  actionBar := 1 / 2
  pause := fun _ ↦ 1
  loading := fun c _ ↦ match c with
    | .inr (.inr (.inr _)) => 0
    | _ => 1
  start := fun _ ↦ 0
  schedule := []

theorem data_admissible : data.Admissible := by decide +kernel

def drive (u q : ℝ) (v : Fin 2 → Unit → ℝ) : ℝ :=
  (u + q) * (1 + Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ()))

def gain (z : Unit → Fin 2 → ℝ) : ℝ :=
  1 + (Real.tanh (z () 0) + Real.tanh (z () 1)) / 4

def mind : EquationInstance 2 2 Unit Unit Unit :=
  { data.toInstance data_admissible 1 with
    drive := drive
    residue := PageFamily.presence true
    presence := PageFamily.presence true
    gain := gain
    reads := { (data.toInstance data_admissible 1).reads with
      output := ⟨fun _ ↦ 1, continuous_const⟩ } }

theorem drive_local : LocallyLipschitz
    (fun z : ℝ × ℝ × (Fin 2 → Unit → ℝ) ↦ drive z.1 z.2.1 z.2.2) := by
  have hv (b : Fin 2) : LocallyLipschitz
      (fun z : ℝ × ℝ × (Fin 2 → Unit → ℝ) ↦ Saturation.magnitude (z.2.2 b ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval ()).comp ((LipschitzWith.eval b).comp
        (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  exact localLipschitz_real_mul
    (LipschitzWith.prod_fst.locallyLipschitz.add
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz)
    (((LocallyLipschitz.const 1).add (hv 0)).add (hv 1))

theorem drive_branch (q : ℝ) : LocallyLipschitz
    (fun z : ℝ × (Fin 2 → Unit → ℝ) ↦ drive z.1 q z.2) := by
  exact drive_local.comp (show LocallyLipschitz
    (fun z : ℝ × (Fin 2 → Unit → ℝ) ↦ (z.1, q, z.2)) from
      LipschitzWith.prod_fst.locallyLipschitz.prodMk
        ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))

theorem drive_bounds {u q : ℝ} (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (v : Fin 2 → Unit → ℝ) : 0 ≤ drive u q v ∧ drive u q v ≤ 3 * (u + 1) := by
  have hq' : 0 ≤ q ∧ q ≤ 1 := by rcases hq with rfl | hq <;> simp_all
  have h := PageFamily.value_bounds v
  dsimp [drive]
  constructor
  · exact mul_nonneg (by linarith) (by linarith [h.1])
  · nlinarith [mul_nonneg (show 0 ≤ u + q by linarith) (show
      0 ≤ 2 - (Saturation.magnitude (v 0 ()) + Saturation.magnitude (v 1 ())) by linarith)]

theorem gain_local : LocallyLipschitz gain := by
  have hz (b : Fin 2) : LocallyLipschitz
      (fun z : Unit → Fin 2 → ℝ ↦ Real.tanh (z () b)) :=
    Saturation.tanh_lipschitz.locallyLipschitz.comp
      ((LipschitzWith.eval b).comp (LipschitzWith.eval ())).locallyLipschitz
  exact (LocallyLipschitz.const 1).add
    (localLipschitz_real_mul ((hz 0).add (hz 1)) (LocallyLipschitz.const (4 : ℝ)⁻¹))

theorem gain_bounds (z : Unit → Fin 2 → ℝ) (hz : 0 ≤ z) : 1 ≤ gain z ∧ gain z < 3 / 2 := by
  have h0 : 0 ≤ Real.tanh (z () 0) := by
    simpa using Saturation.tanh_strictMono.monotone (hz () 0)
  have h1 : 0 ≤ Real.tanh (z () 1) := by
    simpa using Saturation.tanh_strictMono.monotone (hz () 1)
  have h2 := (abs_lt.mp (Real.abs_tanh_lt_one (z () 0))).2
  have h3 := (abs_lt.mp (Real.abs_tanh_lt_one (z () 1))).2
  dsimp [gain]
  constructor <;> linarith

theorem regular : PresenceIndependentRegularity mind.drift := by
  have A := data.regular data_admissible
  refine {
    transform := A.transform
    drive := fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz (drive_branch q) _
    residue := fun _ _ ↦ ⟨1, (PageFamily.presence_lipschitz true).mono inter_subset_left⟩
    presence := fun _ _ ↦ ⟨1, (PageFamily.presence_lipschitz true).mono inter_subset_left⟩
    reward := A.reward
    response := A.response
    gain := lipschitzOnBalls_of_locallyLipschitz gain_local _
    beta_nonnegative := A.beta_nonnegative
    beta_le_one := A.beta_le_one
    drive_growth := ⟨3, by norm_num, ?_⟩
    reward_growth := A.reward_growth
    response_growth := A.response_growth
    gain_bound := ⟨2, by norm_num, ?_⟩ }
  · intro u hu q hq v
    have h := drive_bounds hu hq v
    change |drive u q v| ≤ _
    rw [abs_of_nonneg h.1]
    nlinarith [norm_nonneg v]
  · intro z hz
    have h := gain_bounds z hz
    change |gain z| ≤ 2
    rw [abs_of_pos (by linarith)]
    linarith

theorem admission : InstanceAdmission mind := by
  let : DecidableEq Unit := Classical.decEq Unit
  have A := data.admission data_admissible (e := 1) (by norm_num)
  refine {
    value_dimension := A.value_dimension
    horizon_positive := A.horizon_positive
    horizon_distinct := A.horizon_distinct
    rate_positive := A.rate_positive
    rate_distinct := A.rate_distinct
    learning_positive := A.learning_positive
    binding_positive := A.binding_positive
    binding_lt_one := A.binding_lt_one
    awareness_nonnegative := A.awareness_nonnegative
    pause_positive := A.pause_positive
    primary_sensed := A.primary_sensed
    regular := regular
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz drive_local _
    presence_differentiable := fun r hr ↦
      (PageFamily.presence_deriv true r hr).differentiableAt.differentiableWithinAt
    presence_derivative_lipschitz := PageFamily.presence_derivative_regular true
    transform_bounded_lipschitz := A.transform_bounded_lipschitz
    response_bounded_lipschitz := A.response_bounded_lipschitz
    attention_bounded_lipschitz := A.attention_bounded_lipschitz
    output_bounded_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const 1).lipschitzOnWith⟩
    transform_growth := A.transform_growth
    residue_growth := PageFamily.presence_growth true
    presence_growth := PageFamily.presence_growth true
    delivery_lipschitz := A.delivery_lipschitz
    delivery_growth := A.delivery_growth
    attention_lipschitz := A.attention_lipschitz
    output_lipschitz := LocallyLipschitz.const 1
    attention_growth := A.attention_growth
    output_growth := ⟨1, by norm_num, fun z ↦ by
      change |(1 : ℝ)| ≤ 1 * (1 + ‖z.val‖)
      simp⟩
    drive_nonnegative := fun u hu q hq v ↦ (drive_bounds hu hq v).1
    drive_input_monotone := ?_
    drive_attended := ?_
    drive_magnitude_monotone := ?_
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [mind, drive]
    presence_nonnegative := (PageFamily.presence_order true).1
    presence_monotone := (PageFamily.presence_order true).2.1
    presence_zero := (PageFamily.presence_order true).2.2
    gain_positive := fun z hz ↦ lt_of_lt_of_le (by norm_num) (gain_bounds z hz).1
    gain_monotone := ?_
    delivery_nonnegative := A.delivery_nonnegative
    delivery_zero := A.delivery_zero
    response_zero := A.response_zero
    response_monotone := A.response_monotone
    attention_activity_monotone := A.attention_activity_monotone
    attention_value_monotone := A.attention_value_monotone
    output_activity_monotone := fun _ _ _ _ ↦ le_rfl
    output_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)
    amplitude_lipschitz := A.amplitude_lipschitz
    amplitude_growth := A.amplitude_growth
    activity_amplitude_bounded := A.activity_amplitude_bounded
    activity_noise_present := A.activity_noise_present
    relation_noise_present := A.relation_noise_present
    value_noise_present := A.value_noise_present
    trace_noise_zero := A.trace_noise_zero }
  · intro q hq v u hu w hw huw
    have h := PageFamily.value_bounds v
    change drive u q v ≤ drive w q v
    unfold drive
    exact mul_le_mul_of_nonneg_right (add_le_add huw le_rfl) (by linarith)
  · intro u hu v
    have h := (PageFamily.value_bounds v).1
    change drive u 0 v < drive u 1 v
    unfold drive
    nlinarith
  · intro u hu q hq v w hvw
    have hq' : 0 ≤ q := by rcases hq with rfl | hq <;> simp_all
    have h0 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 0 ()))
      (abs_nonneg (w 0 ())) (hvw 0 ())
    have h1 := Saturation.ratio_strictMono.monotoneOn (abs_nonneg (v 1 ()))
      (abs_nonneg (w 1 ())) (hvw 1 ())
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h0) h1) (by linarith)
  · intro u hu q hq v b t
    refine ⟨3 * (u + 1), fun r ↦ ?_⟩
    have h := drive_bounds hu hq (Function.update v b (Function.update (v b) t r))
    simpa only [mind] using (abs_of_nonneg h.1).trans_le h.2
  · intro z hz w hw hzw
    have h0 := Saturation.tanh_strictMono.monotone (hzw () 0)
    have h1 := Saturation.tanh_strictMono.monotone (hzw () 1)
    change gain z ≤ gain w
    unfold gain
    linarith

theorem gain_nonconstant : mind.gain 0 < mind.gain (fun _ _ ↦ 1) := by
  have h : 0 < Real.tanh 1 := by simpa using Saturation.tanh_strictMono (by norm_num : (0 : ℝ) < 1)
  change gain 0 < gain (fun _ _ ↦ 1)
  simp only [gain, Pi.zero_apply, Real.tanh_zero]
  linarith

end
end MindFormal.ConstantReadout
