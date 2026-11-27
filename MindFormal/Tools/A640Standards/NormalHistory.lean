import MindFormal.Tools.A640Standards.MovingTarget

set_option linter.style.header false

namespace MindFormal.A640Standards.MovingTarget
noncomputable section
open Set MeasureTheory CalibrationTransfer

/-- The cumulative path is the original innovation increment and the
actual floor push. Neither term is discarded or replaced by a mean. -/
theorem normal_identity {ν χ H : ℝ} (hν : 0 < ν) (hχ : χ ≠ 0) (hH : 0 ≤ H)
    (x w : C(HorizonTime H, ℝ)) (T p : ℝ → ℝ) (lo hi : Option ℝ)
    (hx : NormalDynamics hH lo hi x w
      (fun s ↦ ν * (T s - x.IccExtend hH s)))
    (upper : hi = none)
    (hT : IntervalIntegrable T volume 0 H) (hp : IntervalIntegrable p volume 0 H) :
    let A := fun s ↦ w.IccExtend hH s-w ⟨0,le_rfl,hH⟩+hx.lower.IccExtend hH s
    x ⟨H,hH,le_rfl⟩/χ-p H =
      Real.exp (-ν*H)*(x ⟨0,le_rfl,hH⟩/χ-p 0)+
      ν*(∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*(T s/χ-p s))-
      filtered ν H p+filtered ν H A/χ := by
  dsimp only
  let A := fun s ↦ w.IccExtend hH s-w ⟨0,le_rfl,hH⟩+hx.lower.IccExtend hH s
  have hA : Continuous A :=
    ((w.IccExtend hH).continuous.sub continuous_const).add (hx.lower.IccExtend hH).continuous
  have hzero := hx.equation ⟨0,le_rfl,hH⟩
  rw [hx.upper_absent upper] at hzero
  simp only [intervalIntegral.integral_same,sub_self,add_zero,
    ContinuousMap.zero_apply,sub_zero] at hzero
  have hl0 : hx.lower ⟨0,le_rfl,hH⟩=0 := by linarith
  have hA0 : A 0=0 := by
    simp only [A,ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem hH _ ⟨le_rfl,hH⟩,
      sub_self,zero_add,hl0]
  have heq (s : ℝ) (hs : s ∈ Icc 0 H) :
      x.IccExtend hH s=x.IccExtend hH 0+
        (∫ t in (0 : ℝ)..s, ν*(T t-x.IccExtend hH t))+A s := by
    have he := hx.equation ⟨s,hs⟩
    rw [hx.upper_absent upper] at he
    simpa only [A,ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem hH _ hs,
      Set.IccExtend_of_mem hH _ ⟨le_rfl,hH⟩,ContinuousMap.zero_apply,sub_zero,
      add_assoc] using he
  have hh := damped_history_from_origin hν hH (x.IccExtend hH) A T
    (x.IccExtend hH).continuous.continuousOn hA.continuousOn hA0 hT heq
  have he := error_identity (ν := ν) hχ (x.IccExtend hH 0) T A p hT
    (hA.intervalIntegrable _ _) hp
  rw [← hh] at he
  have hAp : filtered ν H A=A H-ν*(∫ s in (0 : ℝ)..H, Real.exp (-ν*(H-s))*A s) := by
    simp only [filtered,hA0,mul_zero,sub_zero]
  rw [← hAp] at he
  simpa only [A,ContinuousMap.coe_IccExtend,Set.IccExtend_of_mem hH _ ⟨hH,le_rfl⟩,
    Set.IccExtend_of_mem hH _ ⟨le_rfl,hH⟩] using he

end
end MindFormal.A640Standards.MovingTarget
