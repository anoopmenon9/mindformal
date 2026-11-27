import MindFormal.Example.A630GameLearning.Primitives
import MindFormal.Run.GroupsWorld.FiniteAdmission

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem withFunctions_admitted {J : Type*} [Fintype J]
    (I : EquationInstance 4 2 Unit Unit J) (A : InstanceAdmission I)
    {epsilon : ℝ} (he : 0 < epsilon) : InstanceAdmission (withFunctions I epsilon) := by
  let R : (Unit→ℝ) →L[ℝ] ℝ := (-epsilon) • ContinuousLinearMap.proj ()
  have hR : (fun r : Unit→ℝ ↦ -epsilon*r ()) = ⇑R := by rfl
  have hres : LipschitzOnBalls (fun r : Unit→ℝ ↦ -epsilon*r ()) {r | 0 ≤ r} := by
    rw [hR]
    exact lipschitzOnBalls_of_locallyLipschitz R.lipschitzWith.locallyLipschitz _
  have hresgrowth : PrimitiveGrowth (fun r : Unit→ℝ ↦ -epsilon*r ()) {r | 0 ≤ r} := by
    rw [hR]
    exact primitiveGrowth_of_lipschitz R.lipschitzWith _
  have hout : LocallyLipschitz (fun z : NativeReadState 2 Unit ↦ output epsilon z.val) :=
    (output_lipschitz epsilon).locallyLipschitz.comp isometry_subtype_coe.lipschitzWith.locallyLipschitz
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
    output_bounded_lipschitz := fun _ _ ↦ ?_
    attention_lipschitz := hatt
    output_lipschitz := hout
    attention_growth := A640SharedReports.Source.output_growth epsilon
    output_growth := output_growth epsilon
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
    output_activity_monotone := fun v x y hxy ↦ by
      change epsilon*(x:ℝ)+v 0 ()-v 1 () ≤ epsilon*(y:ℝ)+v 0 ()-v 1 ()
      have hxy' : (x:ℝ) ≤ (y:ℝ) := hxy
      have h := mul_le_mul_of_nonneg_left hxy' he.le
      linarith
    attention_value_monotone := A640SharedReports.Source.output_value_mono he.le
    output_value_monotone := output_value_mono epsilon}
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
  · refine ⟨‖epsilon‖₊+2,LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    have h := (output_lipschitz epsilon).comp
      (isometry_subtype_coe.lipschitzWith : LipschitzWith 1 (fun z : NativeReadState 2 Unit ↦ z.val))
    simpa only [withFunctions,ContinuousMap.coe_mk,mul_one,Function.comp_def] using h.dist_le_mul x y
  · intro u hu q hq v b t
    refine ⟨u+3*epsilon,fun r ↦ ?_⟩
    have hall (w : Values) : |drive epsilon u q w| ≤ u+3*epsilon := by
      have hb := drive_bounds he.le hu hq w
      rw [abs_of_nonneg (hu.trans hb.1)]
      exact hb.2
    exact hall _

theorem admitted (a : Fin 2) {epsilon : ℝ} (he : 0 < epsilon) :
    InstanceAdmission (mind a epsilon) :=
  withFunctions_admitted _ ((groupData a).admission (groupData_admitted a) (sq_pos_of_pos he)) he

theorem gain_nonconstant {epsilon : ℝ} (he : 0 < epsilon) :
    gain epsilon 0 < gain epsilon (fun _ _ ↦ 1) :=
  mul_lt_mul_of_pos_left (A595Trade.Exclusion.gain_nonconstant (by norm_num : (0:ℝ) < 1)) he

end
end MindFormal.A630GameLearning.Source
