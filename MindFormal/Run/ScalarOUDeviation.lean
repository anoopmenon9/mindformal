import MindFormal.Tools.ScalarOU
import MindFormal.Equations.Basic
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.20 / SE1, B6: the deterministic held-target reference as a compact scalar path. -/
def scalarReference {H : ℝ} (ν : ℝ≥0) (target start : ℝ) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ referenceActivity ν target start t, by unfold referenceActivity; fun_prop⟩

/-- 02.20 / SE1, B6 deterministic geometry. With rate,start,target nonnegative, the
held-target exponential is nonnegative at every nonnegative time. It is a
convex combination of start and target, including zero rate. -/
theorem scalarReference_nonnegative (ν : ℝ≥0) {target start t : ℝ}
    (hT : 0 ≤ target) (hs : 0 ≤ start) (ht : 0 ≤ t) :
    0 ≤ referenceActivity ν target start t := by
  have he : Real.exp (-(ν : ℝ)*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ν.coe_nonneg) ht)
  have hp := Real.exp_pos (-(ν : ℝ)*t)
  unfold referenceActivity
  nlinarith [mul_nonneg (sub_nonneg.mpr he) hT,mul_nonneg hp.le hs]

/-- 02.20 / SE1, B6 deterministic geometry. At rate>=0 and 0<=t<=H the held-target
reference is at most max(start,reference(H)), for arbitrary real start and
target. This retains the horizon-dependent gap used in the passage upper
bound, rather than replacing it by the infinite-time target. -/
theorem scalarReference_peak (ν : ℝ≥0) (target start : ℝ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) :
    referenceActivity ν target start t ≤ max start (referenceActivity ν target start H) := by
  have he : Real.exp (-(ν : ℝ)*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ν.coe_nonneg) ht.1)
  have heH : Real.exp (-(ν : ℝ)*H) ≤ Real.exp (-(ν : ℝ)*t) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr ν.coe_nonneg)
  by_cases hst : start ≤ target
  · apply le_trans _ (le_max_right _ _)
    unfold referenceActivity
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst) (sub_nonneg.mpr heH)]
  · apply le_trans _ (le_max_left _ _)
    unfold referenceActivity
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hst)) (sub_nonneg.mpr he)]

/-- 02.20 / SE1, B6 deterministic equation. For H,rate,start,target nonnegative the
held-target exponential is a reflected solution with zero driver and zero
regulator. Its ordinary integral equation follows from the derivative of
the displayed exponential. No solution or reflection certificate is input. -/
theorem scalarReference_dynamics {H start target : ℝ} (hH : 0 ≤ H)
    (ν : ℝ≥0) (hT : 0 ≤ target) (hs : 0 ≤ start) :
    ScalarDynamics hH (scalarReference (H := H) ν target start) 0
      (fun t ↦ ν*(target-referenceActivity ν target start t)) := by
  have hc : Continuous (referenceActivity (ν : ℝ) target start) := by
    unfold referenceActivity; fun_prop
  refine ⟨(continuous_const.mul (continuous_const.sub hc)).intervalIntegrable _ _,
    ⟨0,rfl,fun _ _ _ ↦ le_rfl,by intros; rfl,?_⟩,?_⟩
  · intro t
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ referenceActivity_solves (ν : ℝ) target start s)
      ((continuous_const.mul (continuous_const.sub hc)).intervalIntegrable 0 (t : ℝ))
    change referenceActivity ν target start t =
      referenceActivity ν target start 0 + _ + (0-0) + 0
    rw [he]
    ring
  · intro t
    exact scalarReference_nonnegative ν hT hs t.property.1

/-- 02.20 / SE1, B6 deviation from the reference. For H,rate,start,target nonnegative,
every continuous additive driver whose centered absolute value is bounded
by delta>=0 through t yields a constructed reflected OU value within
2 delta of target+(start-target)exp(-nu*t). This is a pathwise bound, not an
assertion that the reference equals the reflected process's mean. -/
theorem scalarOU_reference_deviation {H start target δ : ℝ} (hH : 0 ≤ H)
    (ν : ℝ≥0) (hT : 0 ≤ target) (hs : 0 ≤ start)
    (w : C(HorizonTime H, ℝ)) (t : HorizonTime H) (hδ : 0 ≤ δ)
    (hw : ∀ s, s ≤ t → |w s - w ⟨0, le_rfl, hH⟩| ≤ δ) :
    |scalarOU hH ν target start w t-referenceActivity ν target start t| ≤ 2*δ := by
  let x := scalarOU hH ν target start w
  let y := scalarReference (H := H) ν target start
  have hx := scalarOU_dynamics hH ν target hs w
  have hy := scalarReference_dynamics hH ν hT hs
  have h0 : x ⟨0,le_rfl,hH⟩ = y ⟨0,le_rfl,hH⟩ := by
    rw [scalarOU_initial hH ν target hs w]
    exact (referenceActivity_zero _ _ _).symm
  have forward := scalar_dissipative_comparison hH x y w 0 _ _ hx hy t hδ
    (by rw [h0]; simpa using hδ) (by simpa using hw) (by
      intro s _ hxy
      change (ν : ℝ)*(target-Set.IccExtend hH x s) ≤ ν*(target-y s)
      rw [Set.IccExtend_val hH x s]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy target) ν.coe_nonneg)
  have backward := scalar_dissipative_comparison hH y x 0 w _ _ hy hx t hδ
    (by rw [h0]; simpa using hδ) (by simpa only [ContinuousMap.zero_apply,
      sub_self,zero_sub,abs_neg] using hw) (by
      intro s _ hxy
      change (ν : ℝ)*(target-y s) ≤ ν*(target-Set.IccExtend hH x s)
      rw [Set.IccExtend_val hH x s]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy target) ν.coe_nonneg)
  change |x t-y t| ≤ 2*δ
  exact abs_le.mpr ⟨by linarith,forward⟩

end
end MindFormal
