import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Tools.ScalarComparison
import MindFormal.Equations.FirstCrossing
set_option linter.style.header false

namespace MindFormal.GivenCompleteHistory
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

/-- A zero-innovation scalar equation with the ordinary minimal activity
floor and a held nonnegative target is exactly the exponential curve.
This is uniqueness by scalar comparison, not another dynamics constructor. -/
theorem scalar_constant_exact {H ν target : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (hT : 0 ≤ target) (x : C(HorizonTime H, ℝ))
    (hx : ScalarDynamics hH x 0 (fun s ↦ ν * (target - x.IccExtend hH s))) :
    ∀ t, x t = referenceActivity ν target (x ⟨0, le_rfl, hH⟩) t := by
  let start := x ⟨0, le_rfl, hH⟩
  let y : C(HorizonTime H, ℝ) :=
    ⟨fun t ↦ referenceActivity ν target start t, by
      unfold referenceActivity
      fun_prop⟩
  have hy0 : ∀ t, 0 ≤ y t := by
    intro t
    have he := Real.exp_pos (-ν * (t : ℝ))
    have he1 : Real.exp (-ν * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [t.property.1])
    have hs := hx.nonnegative ⟨0, le_rfl, hH⟩
    change 0 ≤ target + (start - target) * Real.exp (-ν * (t : ℝ))
    nlinarith [mul_nonneg hT (sub_nonneg.mpr he1), mul_nonneg hs he.le]
  have hd (s : ℝ) : HasDerivAt (referenceActivity ν target start)
      (ν * (target - referenceActivity ν target start s)) s := by
    convert ((((hasDerivAt_id s).const_mul (-ν)).exp).const_mul
      (start - target)).const_add target using 1
    · funext z
      dsimp only [referenceActivity, id]
    · dsimp only [referenceActivity, id]
      ring
  have hi : IntervalIntegrable (fun s ↦ ν * (target - referenceActivity ν target start s))
      volume 0 H := by unfold referenceActivity; apply Continuous.intervalIntegrable; fun_prop
  have hy : ScalarDynamics hH y 0 (fun s ↦ ν * (target - referenceActivity ν target start s)) := by
    refine ⟨hi, ⟨0, rfl, monotone_const, fun _ _ _ _ ↦ rfl, ?_⟩, hy0⟩
    intro t
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s (_ : s ∈ uIcc (0 : ℝ) t) ↦ hd s)
      (hi.mono_set (by
        rw [uIcc_of_le t.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl t.property.2))
    simpa only [y, ContinuousMap.coe_mk, referenceActivity_zero,
      ContinuousMap.zero_apply, sub_zero, add_zero, zero_add, add_comm] using
      (eq_add_of_sub_eq hh.symm)
  intro t
  have hxy := scalar_dissipative_comparison hH x y 0 0 _ _ hx hy t le_rfl
    (by simp [y, start, referenceActivity_zero]) (by intro s _; simp)
    (by
      intro s _ hs
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
      change referenceActivity ν target start s ≤ x s at hs
      nlinarith)
  have hyx := scalar_dissipative_comparison hH y x 0 0 _ _ hy hx t le_rfl
    (by simp [y, start, referenceActivity_zero]) (by intro s _; simp)
    (by
      intro s _ hs
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
      change x s ≤ referenceActivity ν target start s at hs
      nlinarith)
  change x t - referenceActivity ν target start t ≤ 2 * 0 at hxy
  change referenceActivity ν target start t - x t ≤ 2 * 0 at hyx
  linarith

end
end MindFormal.GivenCompleteHistory
