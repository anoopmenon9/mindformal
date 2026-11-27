import MindFormal.Example.PageFamily
import MindFormal.Run.ConstantAdapter

set_option linter.style.header false

namespace MindFormal.CompanionTransactions.KernelWitness
noncomputable section
open Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev Coord := CoordinateIndex (Fin 2) 2 Unit Unit
abbrev State := MindState (Fin 2) 2 Unit Unit
abbrev Values := Fin 2 → Unit → ℝ

/-- The source permits every fixed g,beta in (0,1), and fixes three
strictly positive original scalar loadings for the entire continuation. -/
structure Parameters where
  g : ℝ
  beta : ℝ
  activityNoise : ℝ
  relationNoise : ℝ
  valueNoise : ℝ
  g_pos : 0 < g
  g_lt_one : g < 1
  beta_pos : 0 < beta
  beta_lt_one : beta < 1
  activityNoise_pos : 0 < activityNoise
  relationNoise_pos : 0 < relationNoise
  valueNoise_pos : 0 < valueNoise

def page (P : Parameters) : PageFamily.Parameters 2 where
  activity := ⟨1, 1, P.g, by norm_num, by norm_num, P.g_pos, P.g_lt_one⟩
  a := 1
  m := 1
  s := 1
  rate := 1
  β := P.beta
  awareness := 1
  attention := 1
  action := 0
  pause := fun _ ↦ 1
  outputs := fun i ↦ i == 0
  saturated := true
  κ := LinearMap.id
  a_pos := by norm_num
  m_pos := by norm_num
  s_pos := by norm_num
  rate_pos := by norm_num
  β_pos := P.beta_pos
  β_lt_one := P.beta_lt_one
  awareness_nonneg := by norm_num
  attention_nonneg := by norm_num
  action_nonneg := le_rfl
  pause_pos := fun _ ↦ by norm_num
  κ_nonnegative := fun _ h ↦ h

def outputLinear : (ℝ × Values) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj ()).comp (ContinuousLinearMap.proj (0 : Fin 2))).comp
      (ContinuousLinearMap.snd ℝ ℝ Values) -
    ((ContinuousLinearMap.proj ()).comp (ContinuousLinearMap.proj (1 : Fin 2))).comp
      (ContinuousLinearMap.snd ℝ ℝ Values)

def matrix (P : Parameters) (c : Coord) (j : Fin 3) : ℝ :=
  match c with
  | .inl _ => if j = 1 then P.relationNoise else 0
  | .inr (.inl _) => if j = 0 then P.activityNoise else 0
  | .inr (.inr (.inl _)) => if j = 2 then P.valueNoise else 0
  | .inr (.inr (.inr _)) => 0

/-- The declared member: two contents, two live value kinds, the full
pool and both II writers, rational presence, identity reward and response,
three original drivers and a native value-difference output. Only x is
reflected, at zero; no relation or value has a cap. -/
def mind (P : Parameters) : EquationInstance 2 2 Unit Unit (Fin 3) :=
  { PageFamily.mind (page P) with
    η := fun _ ↦ 1
    drive := fun _ q _ ↦ q
    residue := fun _ ↦ 0
    gain := fun _ ↦ 1
    reads := {
      attention := 0
      output := ⟨fun z ↦ outputLinear z.val,
        outputLinear.continuous.comp continuous_subtype_val⟩
      outputs := fun i ↦ i == 0
      awarenessBar := 1
      attentionBar := 1
      actionBar := 0 }
    amplitude := fun _ ↦ matrix P }

theorem regular (P : Parameters) : PresenceIndependentRegularity (mind P).drift := by
  let h := PageFamily.regular (page P)
  refine { h with
    drive := fun _ _ ↦ lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const _) _
    residue := lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const 0) _
    gain := lipschitzOnBalls_of_locallyLipschitz (LocallyLipschitz.const 1) _
    drive_growth := ?_
    gain_bound := ⟨1, by norm_num, fun _ _ ↦ by change |(1:ℝ)| ≤ 1; norm_num⟩ }
  refine ⟨1, by norm_num, fun u hu q hq v ↦ ?_⟩
  change |q| ≤ 1 * (1 + u + ‖v‖)
  rcases hq with rfl | hq
  · norm_num only [abs_zero, one_mul]
    linarith [norm_nonneg v]
  · have he : q = 1 := Set.mem_singleton_iff.mp hq
    subst q
    norm_num only [abs_one, one_mul]
    linarith [norm_nonneg v]

theorem admission (P : Parameters) : InstanceAdmission (mind P) := by
  let h := PageFamily.admission (page P)
  refine { h with
    learning_positive := fun _ ↦ by norm_num [mind]
    regular := regular P
    drive_bounded_lipschitz := lipschitzOnBalls_of_locallyLipschitz
      (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz _
    attention_bounded_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩
    output_bounded_lipschitz := fun _ _ ↦
      ⟨‖outputLinear‖₊ * 1,
        (outputLinear.lipschitzWith.comp (LipschitzWith.subtype_val _)).lipschitzOnWith⟩
    residue_growth := ⟨0, le_rfl, fun _ _ ↦ by simp [mind]⟩
    attention_lipschitz := (LipschitzWith.const 0).locallyLipschitz
    output_lipschitz := (outputLinear.lipschitzWith.comp
      (LipschitzWith.subtype_val _)).locallyLipschitz
    attention_growth := ⟨0, le_rfl, fun _ ↦ by simp [mind]⟩
    output_growth := ?_
    drive_nonnegative := fun _ _ _ hq _ ↦ by
      rcases hq with rfl | hq
      · exact le_rfl
      · simpa only [Set.mem_singleton_iff.mp hq, mind] using (zero_le_one : (0:ℝ) ≤ 1)
    drive_input_monotone := fun _ _ _ _ _ _ _ _ ↦ le_rfl
    drive_attended := fun _ _ _ ↦ by norm_num [mind]
    drive_magnitude_monotone := fun _ _ _ _ _ _ _ ↦ le_rfl
    drive_magnitude_bounded := fun _ _ q _ _ _ _ ↦ ⟨|q|, fun _ ↦ le_rfl⟩
    drive_zero := fun _ ↦ rfl
    gain_positive := fun _ _ ↦ by norm_num [mind]
    gain_monotone := fun _ _ _ _ _ ↦ le_rfl
    attention_activity_monotone := fun _ _ _ _ ↦ le_rfl
    attention_value_monotone := fun _ _ ↦ Or.inl (fun _ _ _ _ _ ↦ le_rfl)
    output_activity_monotone := fun _ _ _ _ ↦ le_rfl
    output_value_monotone := ?_
    amplitude_lipschitz := fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
    amplitude_growth := primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := fun _ _ _ _ ↦ rfl }
  · refine ⟨2, by norm_num, fun z ↦ ?_⟩
    change |z.val.2 0 () - z.val.2 1 ()| ≤ 2 * (1 + ‖z.val‖)
    have h0 : |z.val.2 0 ()| ≤ ‖z.val‖ :=
      (norm_le_pi_norm (z.val.2 (0 : Fin 2)) ()).trans
        ((norm_le_pi_norm z.val.2 (0 : Fin 2)).trans (norm_snd_le _))
    have h1 : |z.val.2 1 ()| ≤ ‖z.val‖ :=
      (norm_le_pi_norm (z.val.2 (1 : Fin 2)) ()).trans
        ((norm_le_pi_norm z.val.2 (1 : Fin 2)).trans (norm_snd_le _))
    exact (abs_sub _ _).trans (by linarith)
  · intro b t
    cases t
    fin_cases b
    · left
      intro x v r s hrs
      simpa [mind, outputLinear] using sub_le_sub_right hrs (v 1 ())
    · right
      intro x v r s hrs
      simpa [mind, outputLinear] using sub_le_sub_left hrs (v 0 ())
  · refine ⟨P.activityNoise, fun _ _ _ ↦
      (pi_norm_le_iff_of_nonneg P.activityNoise_pos.le).mpr ?_⟩
    intro j
    change ‖if j = 0 then P.activityNoise else 0‖ ≤ P.activityNoise
    split_ifs <;> simp [abs_of_pos P.activityNoise_pos, P.activityNoise_pos.le]
  · intro _ _ _ hz
    exact P.activityNoise_pos.ne' (by simpa [mind, matrix] using congrFun hz 0)
  · intro _ _ _ _ hz
    exact P.relationNoise_pos.ne' (by simpa [mind, matrix] using congrFun hz 1)
  · intro _ _ _ _ hz
    exact P.valueNoise_pos.ne' (by simpa [mind, matrix] using congrFun (congrFun hz 0) 2)

def constantNoise (P : Parameters) : ConstantInstanceNoise (mind P) :=
  ⟨matrix P, fun _ ↦ rfl⟩

def startValue : State
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (_, b, _))) => if b = 0 then 0 else 1
  | .inr (.inr (.inr _)) => 1

def start : PhysicalState 2 2 Unit Unit :=
  ⟨startValue, ⟨fun _ ↦ le_rfl, fun _ _ ↦ zero_le_one⟩⟩

theorem original_loading_positive (P : Parameters)
    (z : InstanceArguments 2 2 Unit Unit) :
    (∀ i, 0 < (mind P).amplitude z (.inr (.inl i)) 0) ∧
    (∀ i j, 0 < (mind P).amplitude z (.inl (i,j)) 1) ∧
    (∀ i b t, 0 < (mind P).amplitude z (.inr (.inr (.inl (i,b,t)))) 2) :=
  ⟨fun _ ↦ P.activityNoise_pos, fun _ _ ↦ P.relationNoise_pos,
    fun _ _ _ ↦ P.valueNoise_pos⟩

end
end MindFormal.CompanionTransactions.KernelWitness
