import MindFormal.Example.A695GamesRoles.LearnerPrimitives
import MindFormal.Tools.A695GamesRoles.RetainedCalendar

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
open A630GameLearning.Source

def withFunctions {J : Type*} (I : EquationInstance 7 2 Unit Unit J)
    (epsilon : ℝ) : EquationInstance 7 2 Unit Unit J :=
  {I with
    drive := drive epsilon
    residue := fun r ↦ -epsilon*r ()
    gain := gain epsilon
    reads := {I.reads with attention := ⟨fun z ↦ attention epsilon z.val,
      (A640SharedReports.Source.output_lipschitz epsilon).continuous.comp continuous_subtype_val⟩}}

theorem withFunctions_admitted {J : Type*} [Fintype J]
    (I : EquationInstance 7 2 Unit Unit J) (A : InstanceAdmission I)
    {epsilon : ℝ} (he : 0 < epsilon) : InstanceAdmission (withFunctions I epsilon) := by
  let R : (Unit→ℝ) →L[ℝ] ℝ := (-epsilon) • ContinuousLinearMap.proj ()
  have hR : (fun r : Unit→ℝ ↦ -epsilon*r ()) = ⇑R := rfl
  have hres : LipschitzOnBalls (fun r : Unit→ℝ ↦ -epsilon*r ()) {r | 0 ≤ r} := by
    rw [hR]
    exact lipschitzOnBalls_of_locallyLipschitz R.lipschitzWith.locallyLipschitz _
  have hresgrowth : PrimitiveGrowth (fun r : Unit→ℝ ↦ -epsilon*r ()) {r | 0 ≤ r} := by
    rw [hR]
    exact primitiveGrowth_of_lipschitz R.lipschitzWith _
  have hatt : LocallyLipschitz (fun z : NativeReadState 2 Unit ↦ attention epsilon z.val) :=
    (A640SharedReports.Source.output_lipschitz epsilon).locallyLipschitz.comp
      isometry_subtype_coe.lipschitzWith.locallyLipschitz
  refine {A with
    regular := {A.regular with
      drive := fun q _ ↦ drive_branch epsilon q
      residue := hres
      gain := gain_regular epsilon
      drive_growth := ?_
      gain_bound := ?_}
    drive_bounded_lipschitz := drive_regular epsilon
    residue_growth := hresgrowth
    attention_bounded_lipschitz := fun _ _ ↦ ?_
    attention_lipschitz := hatt
    attention_growth := A640SharedReports.Source.output_growth epsilon
    drive_nonnegative := fun u hu q hq v ↦ hu.trans (drive_bounds he.le hu hq v).1
    drive_input_monotone := fun q _ v ↦ (drive_order he).1 q v
    drive_attended := fun u _ v ↦ (drive_order he).2.1 u v
    drive_magnitude_monotone := fun u hu q _ v w h ↦ (drive_order he).2.2 u hu q v w h
    drive_magnitude_bounded := ?_
    drive_zero := fun v ↦ by simp [withFunctions,drive,Saturation.ratio]
    gain_positive := fun z hz ↦ he.trans_le (gain_bounds he.le z hz).1
    gain_monotone := fun z hz w hw hzw ↦ mul_le_mul_of_nonneg_left
      (A595Trade.Exclusion.gain_mono (by norm_num : (0:ℝ) ≤ 1) hz hw hzw) he.le
    attention_activity_monotone := fun v x y hxy ↦ by
      change (x:ℝ)+epsilon*(v 0 ()-v 1 ()) ≤ (y:ℝ)+epsilon*(v 0 ()-v 1 ())
      exact add_le_add hxy le_rfl
    attention_value_monotone := A640SharedReports.Source.output_value_mono he.le}
  · refine ⟨1+3*epsilon,by positivity,fun u hu q hq v ↦ ?_⟩
    have hb := drive_bounds he.le hu hq v
    change |drive epsilon u q v| ≤ _
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v,mul_nonneg he.le hu,mul_nonneg he.le (norm_nonneg v)]
  · refine ⟨3*epsilon,by positivity,fun z hz ↦ ?_⟩
    change |gain epsilon z| ≤ _
    rw [abs_of_pos (he.trans_le (gain_bounds he.le z hz).1)]
    exact (gain_bounds he.le z hz).2
  · refine ⟨1+2*‖epsilon‖₊,LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    have h := (A640SharedReports.Source.output_lipschitz epsilon).comp
      (isometry_subtype_coe.lipschitzWith : LipschitzWith 1 (fun z : NativeReadState 2 Unit ↦ z.val))
    simpa only [withFunctions,ContinuousMap.coe_mk,mul_one,Function.comp_def,attention] using
      h.dist_le_mul x y
  · intro u hu q hq v b t
    refine ⟨u+3*epsilon,fun r ↦ ?_⟩
    have hall (w : Values) : |drive epsilon u q w| ≤ u+3*epsilon := by
      have hb := drive_bounds he.le hu hq w
      rw [abs_of_nonneg (hu.trans hb.1)]
      exact hb.2
    exact hall _

def mind (a : Fin 2) (multiplier : ℕ) (epsilon : ℝ) (he : 0 < epsilon) :
    EquationInstance 7 2 Unit Unit Sources :=
  let I := withFunctions
    ((groupData a multiplier).toInstance (groupData_admitted a multiplier) (epsilon^12))
    (epsilon^6)
  {I with
    activity := {I.activity with ν := (epsilon^3)⁻¹,ν_pos := inv_pos.mpr (pow_pos he 3)}
    rate := fun _ ↦ epsilon^3
    η := fun b ↦ (if a=0 then epsilon^6 else epsilon)*I.η b
    pause := fun c ↦ if c then 1/5 else
      if a=0 then RetainedCalendar.period epsilon else 1}

theorem admitted (a : Fin 2) (multiplier : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    InstanceAdmission (mind a multiplier epsilon he) := by
  have A := withFunctions_admitted _
    ((groupData a multiplier).admission (groupData_admitted a multiplier) (pow_pos he 12))
    (pow_pos he 6)
  refine {A with
    regular := {A.regular with}
    rate_positive := fun _ ↦ pow_pos he 3
    rate_distinct := fun _ _ _ ↦ Subsingleton.elim _ _
    learning_positive := ?_
    pause_positive := ?_}
  · intro b
    exact mul_pos (by split_ifs <;> positivity) (A.learning_positive b)
  · intro c
    cases c
    · change 0 < if a=0 then RetainedCalendar.period epsilon else 1
      split_ifs
      · linarith [RetainedCalendar.period_gt he]
      · norm_num
    · norm_num [mind]

def constantNoise (a : Fin 2) (multiplier : ℕ) (epsilon : ℝ) (he : 0 < epsilon) :
    ConstantInstanceNoise (mind a multiplier epsilon he) :=
  ⟨fun c j ↦ epsilon^12*(groupData a multiplier).loading c j,fun _ ↦ rfl⟩

theorem unequal_rates (a : Fin 2) (multiplier : ℕ) {epsilon : ℝ} (he : 0 < epsilon) :
    0 < (mind a multiplier epsilon he).η 0 ∧
      (mind a multiplier epsilon he).η 0 < (mind a multiplier epsilon he).η 1 := by
  norm_num [mind,withFunctions,RationalMind.toInstance,groupData,data]
  split_ifs <;> constructor <;> nlinarith [pow_pos he 6]

end
end MindFormal.A695GamesRoles.Learner
