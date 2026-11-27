import MindFormal.Tools.ReflectedOU.IntegratingFactor
import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

def targetBase {H : ℝ} (hH : 0 ≤ H) (ν x₀ : ℝ) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ expConv ν x₀ T t, by
    have hc := (expConv_integral hH hT (ν := ν) (x₀ := x₀)).1.continuousOn
    rw [uIcc_of_le hH] at hc
    exact hc.domRestrict⟩

/-- The complete moving-target part of J2's integrating-factor driver. -/
def weightedTarget {H : ℝ} (hH : 0 ≤ H) (ν x₀ : ℝ) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ Real.exp (ν*t) * targetBase hH ν x₀ T hT t, by fun_prop⟩

theorem weightedTarget_eq {H : ℝ} (hH : 0 ≤ H) (ν x₀ : ℝ) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (t : HorizonTime H) :
    weightedTarget hH ν x₀ T hT t =
      x₀ + ν * ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (ν*s) * T s := by
  change Real.exp (ν*t) * (Real.exp (-ν*t) * _) = _
  rw [← mul_assoc, ← Real.exp_add]
  simp

private theorem integral_split {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H)
    (x y z : C(HorizonTime H, ℝ)) (he : ∀ r, x r = y r + z r)
    (t : HorizonTime H) :
    (∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - x.IccExtend hH s)) =
      (∫ s in (0 : ℝ)..(t : ℝ), ν * (T s - y.IccExtend hH s)) -
      (∫ s in (0 : ℝ)..(t : ℝ), ν * z.IccExtend hH s) := by
  have hTi := hT.mono_set (by
    rw [uIcc_of_le t.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2)
  rw [← intervalIntegral.integral_sub
    ((hTi.sub ((y.IccExtend hH).continuous.intervalIntegrable _ _)).const_mul ν)
    (((z.IccExtend hH).continuous.intervalIntegrable _ _).const_mul ν)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  let r : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
  dsimp only
  rw [show x.IccExtend hH s = x r from Set.IccExtend_val hH x r,
      show y.IccExtend hH s = y r from Set.IccExtend_val hH y r,
      show z.IccExtend hH s = z r from Set.IccExtend_val hH z r, he]
  ring

/-- J2 for every scalar reflected linear equation with an integrable moving
target and its original continuous innovation. No target, regulator or noise
is frozen. The canonical C1 integration-by-parts lift does not differentiate
the innovation and permits contact with the physical zero floor. -/
theorem reflected_target_formula {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) (hw : w ⟨0, le_rfl, hH⟩ = 0)
    (hx : ScalarDynamics hH x w (fun s ↦ (ν : ℝ) * (T s - x.IccExtend hH s))) :
    ∀ t, x t = Real.exp (-(ν : ℝ)*t) * floorReflection
      (weightedTarget hH ν (x ⟨0, le_rfl, hH⟩) T hT + lift hH ν w) t := by
  let x₀ := x ⟨0, le_rfl, hH⟩
  let base := targetBase hH (ν : ℝ) x₀ T hT
  let M := weightedTarget hH (ν : ℝ) x₀ T hT + lift hH ν w
  let Z := decay (ν : ℝ) M
  let K := floorRegulatorCM M
  let X := decay (ν : ℝ) (floorReflection M)
  have hM0 : M ⟨0, le_rfl, hH⟩ = x₀ := by
    change Real.exp ((ν : ℝ)*0) * expConv ν x₀ T 0 + lift hH ν w ⟨0, le_rfl, hH⟩ = x₀
    rw [expConv_zero, lift_zero, hw]
    simp
  have hK0 : K ⟨0, le_rfl, hH⟩ = 0 :=
    (floorReflection_initial hH M (hM0 ▸ hx.nonnegative _)).1
  have hX0 : X ⟨0, le_rfl, hH⟩ = x₀ := by
    change Real.exp (-(ν : ℝ)*0) * floorReflection M ⟨0, le_rfl, hH⟩ = _
    rw [(floorReflection_initial hH M (hM0 ▸ hx.nonnegative _)).2, hM0]
    simp
  have hZ (r : HorizonTime H) : Z r = base r + decay (ν : ℝ) (lift hH ν w) r := by
    change Real.exp (-(ν : ℝ)*r) *
      (Real.exp ((ν : ℝ)*r) * base r + lift hH ν w r) = _
    have hi : Real.exp (-(ν : ℝ)*r) * Real.exp ((ν : ℝ)*r) = 1 := by
      rw [← Real.exp_add]; simp
    rw [mul_add, ← mul_assoc, hi, one_mul]
    rfl
  have hZeq (t : HorizonTime H) : Z t = x₀ +
      (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (T s - Z.IccExtend hH s)) + w t := by
    have hb := (expConv_integral hH hT (ν := (ν : ℝ)) (x₀ := x₀)).2
      0 t le_rfl t.property.1 t.property.2
    rw [expConv_zero] at hb
    have hn := lift_resolvent hH (ν : ℝ) w t
    have hi := integral_split hH (ν : ℝ) T hT Z base (decay (ν : ℝ) (lift hH ν w)) hZ t
    have hnoise : (∫ s in (0 : ℝ)..(t : ℝ),
        (ν : ℝ) * (decay (ν : ℝ) (lift hH ν w)).IccExtend hH s) =
        (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * Real.exp (-(ν : ℝ)*s) *
          (lift hH ν w).IccExtend hH s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      let r : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
      dsimp only
      rw [show (decay (ν : ℝ) (lift hH ν w)).IccExtend hH s =
          decay (ν : ℝ) (lift hH ν w) r from
          Set.IccExtend_val hH (decay (ν : ℝ) (lift hH ν w)) r,
        show (lift hH ν w).IccExtend hH s = lift hH ν w r from Set.IccExtend_val hH (lift hH ν w) r]
      change (ν : ℝ) * (Real.exp (-(ν : ℝ)*s) * _) = _
      ring
    rw [hnoise] at hi
    have hbase : (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) *
        (T s - base.IccExtend hH s)) =
        (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (T s - expConv ν x₀ T s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      let r : HorizonTime H := ⟨s, hs.1, hs.2.trans t.property.2⟩
      dsimp only
      rw [show base.IccExtend hH s = base r from Set.IccExtend_val hH base r]
      rfl
    rw [hbase] at hi
    rw [hZ t, hi]
    change base t + Real.exp (-(ν : ℝ)*t) * lift hH ν w t = _
    change base t - x₀ = _ at hb
    linarith
  have hXZ (r : HorizonTime H) : X r = Z r + decay (ν : ℝ) K r := by
    change Real.exp (-(ν : ℝ)*r) * (M r + K r) =
      Real.exp (-(ν : ℝ)*r) * M r + Real.exp (-(ν : ℝ)*r) * K r
    ring
  have hXd : ScalarDynamics hH X w
      (fun s ↦ (ν : ℝ) * (T s - X.IccExtend hH s)) := by
    refine ⟨(hT.sub ((X.IccExtend hH).continuous.intervalIntegrable _ _)).const_mul _,
      ⟨lowerRegulator hH ν K, ?_, lowerRegulator_monotone hH ν.coe_nonneg K
        (floorRegulator_monotone M), ?_, ?_⟩, ?_⟩
    · simp [lowerRegulator, decay, hK0]
    · intro a b hab hp
      apply lowerRegulator_flat hH ν K a b hab
      have he : K a = K b := floorRegulator_flat M a b hab (by
        intro r hr
        have hh := hp r hr
        change 0 < Real.exp (-(ν : ℝ)*r) * floorReflection M r at hh
        exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hh)
      intro r hr
      exact le_antisymm ((floorRegulator_monotone M hr.2).trans_eq he.symm)
        (floorRegulator_monotone M hr.1)
    · intro t
      have hi := integral_split hH (ν : ℝ) T hT X Z (decay (ν : ℝ) K) hXZ t
      rw [hX0, hw, hi]
      change X t = x₀ + _ + (w t - 0) +
        (decay (ν : ℝ) K t + ∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) *
          (decay (ν : ℝ) K).IccExtend hH s)
      linarith [hZeq t, hXZ t]
    · intro t
      exact mul_nonneg (Real.exp_pos _).le (floorReflection_nonnegative M t).2
  intro t
  change x t = X t
  apply le_antisymm
  · exact scalar_same_innovation_order hH x X w _ _ hx hXd t hX0.symm.le (by
      intro s _ hs
      rw [show x.IccExtend hH s = x s from Set.IccExtend_val hH x s,
        show X.IccExtend hH s = X s from Set.IccExtend_val hH X s]
      exact mul_le_mul_of_nonneg_left (by linarith) ν.coe_nonneg)
  · exact scalar_same_innovation_order hH X x w _ _ hXd hx t hX0.le (by
      intro s _ hs
      rw [show x.IccExtend hH s = x s from Set.IccExtend_val hH x s,
        show X.IccExtend hH s = X s from Set.IccExtend_val hH X s]
      exact mul_le_mul_of_nonneg_left (by linarith) ν.coe_nonneg)

end
end MindFormal.A617Judgment
