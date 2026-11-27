import MindFormal.Example.A640SharedReports.Functions

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def withFunctions {J:Type*} (I:EquationInstance 3 2 Unit Unit J)
    (p q:{i // i∈I.primary}) (epsilon:ℝ):EquationInstance 3 2 Unit Unit J:=
  {I with
    drive := drive epsilon
    gain := gain epsilon
    delivery := fun u b ↦ epsilon*Saturation.ratio (u (if b=0 then p else q))
    reads := {I.reads with output := ⟨fun z ↦ output epsilon z.val,
      (output_lipschitz epsilon).continuous.comp continuous_subtype_val⟩}}

theorem delivery_regular {D:Type*} [Fintype D] (p q:D) (epsilon:ℝ):
    LipschitzOnBalls (fun u:D→ℝ ↦ fun b:Fin 2 ↦
      epsilon*Saturation.ratio (u (if b=0 then p else q))) {u | 0 ≤ u}:=by
  intro R _
  refine ⟨‖epsilon‖₊,LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  let i:=if b=0 then p else q
  have hr:=Saturation.ratio_lipschitz.dist_le_mul (x i) (hx.1 i) (y i) (hy.1 i)
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hr
  have hi:|x i-y i| ≤ ‖x-y‖:=by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (x-y) i
  change |epsilon*Saturation.ratio (x i)-epsilon*Saturation.ratio (y i)| ≤ _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hr.trans hi) (abs_nonneg epsilon)

theorem delivery_growth_bound {D:Type*} [Fintype D] (p q:D) {epsilon:ℝ}
    (he:0 ≤ epsilon):PrimitiveGrowth
      (fun u:D→ℝ ↦ fun b:Fin 2 ↦ epsilon*Saturation.ratio (u (if b=0 then p else q)))
      {u | 0 ≤ u}:=by
  refine ⟨epsilon,he,fun u hu ↦ ?_⟩
  have hb:‖fun b:Fin 2 ↦ epsilon*Saturation.ratio (u (if b=0 then p else q))‖ ≤ epsilon:=by
    apply (pi_norm_le_iff_of_nonneg he).mpr
    intro b
    have hr:=Saturation.ratio_bounds (hu (if b=0 then p else q))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he hr.1)]
    nlinarith only [mul_le_mul_of_nonneg_left hr.2.le he]
  exact hb.trans (by nlinarith [norm_nonneg u])

theorem withFunctions_admitted {J:Type*} [Fintype J]
    (I:EquationInstance 3 2 Unit Unit J) (A:InstanceAdmission I)
    (p q:{i // i∈I.primary}) {epsilon:ℝ} (he:0 < epsilon):
    InstanceAdmission (withFunctions I p q epsilon):=by
  have hd:LocallyLipschitz (fun z:ℝ×ℝ×Values ↦ drive epsilon z.1 z.2.1 z.2.2):=drive_local epsilon
  have hout:LocallyLipschitz (fun z:NativeReadState 2 Unit ↦ output epsilon z.val):=
    (output_lipschitz epsilon).locallyLipschitz.comp isometry_subtype_coe.lipschitzWith.locallyLipschitz
  have hgrowth:∃ K:ℝ,0 ≤ K ∧ ∀ u,0 ≤ u → ∀ q∈({0,1}:Set ℝ),∀ v,
      |drive epsilon u q v| ≤ K*(1+u+‖v‖):=by
    refine ⟨1+3*epsilon,by positivity,fun u hu q hq v ↦ ?_⟩
    have hb:=drive_bounds he.le hu hq v
    rw [abs_of_nonneg (hu.trans hb.1)]
    nlinarith [norm_nonneg v,mul_nonneg he.le (norm_nonneg v)]
  refine {A with
    regular:={A.regular with
      drive:=fun q _ ↦ lipschitzOnBalls_of_locallyLipschitz
        (hd.comp (LipschitzWith.prod_fst.locallyLipschitz.prodMk
          ((LocallyLipschitz.const q).prodMk LipschitzWith.prod_snd.locallyLipschitz))) _
      drive_growth:=hgrowth
      reward:=by simpa only [withFunctions,EquationInstance.drift,apply_ite] using
        delivery_regular p.val q.val epsilon
      reward_growth:=by simpa only [withFunctions,EquationInstance.drift,apply_ite,PrimitiveGrowth,
        Set.mem_ofPred_eq] using
        delivery_growth_bound p.val q.val he.le
      gain:=gain_regular epsilon
      gain_bound:=⟨teachingGain*(1+2*epsilon),mul_nonneg teachingGain_positive.le
        (by positivity),fun z hz ↦ ?_⟩}
    drive_bounded_lipschitz:=lipschitzOnBalls_of_locallyLipschitz hd _
    output_bounded_lipschitz:=fun R hR ↦ ?_
    delivery_lipschitz:=delivery_regular p q epsilon
    delivery_growth:=delivery_growth_bound p q he.le
    output_lipschitz:=hout
    output_growth:=output_growth epsilon
    drive_nonnegative:=fun u hu q hq v ↦ hu.trans (drive_bounds he.le hu hq v).1
    drive_input_monotone:=fun q _ v ↦ (drive_order he).1 q v
    drive_attended:=fun u _ v ↦ (drive_order he).2.1 u v
    drive_magnitude_monotone:=fun u hu q _ v w h ↦ (drive_order he).2.2 u hu q v w h
    drive_magnitude_bounded:=?_
    drive_zero:=fun v ↦ by simp [withFunctions,drive]
    gain_positive:=fun z hz ↦ teachingGain_positive.trans_le (gain_bounds he.le z hz).1
    gain_monotone:=fun z hz w hw hzw ↦ mul_le_mul_of_nonneg_left
      (A595Trade.Exclusion.gain_mono he.le hz hw hzw) teachingGain_positive.le
    delivery_nonnegative:=fun u hu b ↦ mul_nonneg he.le (Saturation.ratio_bounds (hu _)).1
    delivery_zero:=by funext b;simp [withFunctions,Saturation.ratio]
    output_activity_monotone:=fun v x y hxy ↦ by
      change (x:ℝ)+epsilon*(v 0 ()-v 1 ()) ≤ (y:ℝ)+epsilon*(v 0 ()-v 1 ())
      exact add_le_add hxy le_rfl
    output_value_monotone:=output_value_mono he.le}
  · change |gain epsilon z| ≤ _
    rw [abs_of_pos (teachingGain_positive.trans_le (gain_bounds he.le z hz).1)]
    exact (gain_bounds he.le z hz).2
  · refine ⟨1+2*‖epsilon‖₊,?_⟩
    have hi:LipschitzWith 1 (fun z:NativeReadState 2 Unit ↦ z.val):=
      isometry_subtype_coe.lipschitzWith
    have hh:=(output_lipschitz epsilon).comp hi
    simpa only [withFunctions,ContinuousMap.coe_mk,mul_one,Function.comp_def] using hh.lipschitzOnWith
  · intro u hu q hq v b t
    refine ⟨(1+2*epsilon)*u+epsilon,fun r ↦ ?_⟩
    change |drive epsilon u q _| ≤ _
    rw [abs_of_nonneg (hu.trans (drive_bounds he.le hu hq _).1)]
    exact (drive_bounds he.le hu hq _).2

end
end MindFormal.A640SharedReports.Source
