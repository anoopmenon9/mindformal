import MindFormal.Tools.ReflectedLinear.Bounds
import MindFormal.Tools.CalibrationTransfer.Transfer

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

theorem reflected_lift_nonnegative_start {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (w : C(HorizonTime H, ℝ)) (hw : 0 ≤ w ⟨0, le_rfl, hH⟩) :
    ScalarDynamics hH (decay ν (floorReflection (lift hH ν w))) w
      (fun s ↦ -(ν : ℝ) * (decay ν (floorReflection (lift hH ν w))).IccExtend hH s) := by
  let M := lift hH (ν : ℝ) w
  let K := floorRegulatorCM M
  let X := decay (ν : ℝ) (floorReflection M)
  have hM0 : M ⟨0,le_rfl,hH⟩ = w ⟨0,le_rfl,hH⟩ := lift_zero hH ν w
  have hMnonneg : 0 ≤ M ⟨0,le_rfl,hH⟩ := by rw [hM0];exact hw
  have hK0 : K ⟨0,le_rfl,hH⟩ = 0 :=
    (floorReflection_initial hH M hMnonneg).1
  have hX0 : X ⟨0,le_rfl,hH⟩ = w ⟨0,le_rfl,hH⟩ := by
    change Real.exp (-ν*0) * floorReflection M ⟨0,le_rfl,hH⟩ = w ⟨0,le_rfl,hH⟩
    rw [(floorReflection_initial hH M hMnonneg).2,hM0]
    simp
  have hc : Continuous (fun s : ℝ ↦ -(ν : ℝ) * X.IccExtend hH s) := by fun_prop
  refine ⟨hc.intervalIntegrable _ _,
    ⟨lowerRegulator hH ν K,?_,lowerRegulator_monotone hH ν.coe_nonneg K
      (floorRegulator_monotone M),?_,?_⟩,?_⟩
  · simp [lowerRegulator,decay,hK0]
  · intro a b hab hp
    apply lowerRegulator_flat hH ν K a b hab
    have he : K a = K b := floorRegulator_flat M a b hab (by
      intro r hr
      have hh := hp r hr
      change 0 < Real.exp (-ν*r)*floorReflection M r at hh
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hh)
    intro r hr
    exact le_antisymm ((floorRegulator_monotone M hr.2).trans_eq he.symm)
      (floorRegulator_monotone M hr.1)
  · intro t
    have hi : (∫ s in (0 : ℝ)..(t : ℝ), -(ν : ℝ) * X.IccExtend hH s) =
        -(∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * Real.exp (-ν*s) * M.IccExtend hH s) -
        (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ) * (decay ν K).IccExtend hH s) := by
      rw [show -(∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ)*Real.exp (-ν*s)*M.IccExtend hH s) -
          (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ)*(decay ν K).IccExtend hH s) =
        -((∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ)*Real.exp (-ν*s)*M.IccExtend hH s) +
          (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ)*(decay ν K).IccExtend hH s)) by ring]
      rw [← intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun s : ℝ ↦
          (ν : ℝ)*Real.exp (-ν*s)*M.IccExtend hH s)).intervalIntegrable 0 (t : ℝ))
        ((by fun_prop : Continuous (fun s : ℝ ↦
          (ν : ℝ)*(decay ν K).IccExtend hH s)).intervalIntegrable 0 (t : ℝ)),
        ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      let r : HorizonTime H := ⟨s,hs.1,hs.2.trans t.property.2⟩
      change -(ν : ℝ)*X.IccExtend hH s =
        -((ν : ℝ)*Real.exp (-ν*s)*M.IccExtend hH s +
          (ν : ℝ)*(decay ν K).IccExtend hH s)
      rw [show X.IccExtend hH s = X r from Set.IccExtend_val hH X r,
        show M.IccExtend hH s = M r from Set.IccExtend_val hH M r,
        show (decay ν K).IccExtend hH s = decay ν K r from
          Set.IccExtend_val hH (decay ν K) r]
      change -(ν : ℝ)*(Real.exp (-ν*s)*(M r+K r)) =
        -((ν*Real.exp (-ν*s)*M r) + (ν*(Real.exp (-ν*s)*K r)))
      ring
    have he := lift_resolvent hH (ν : ℝ) w t
    change Real.exp (-ν*t)*M t + _ = w t at he
    change X t = X ⟨0, le_rfl, hH⟩ + _ + (w t-w ⟨0, le_rfl, hH⟩) + _
    rw [hX0,hi]
    change Real.exp (-ν*t)*(M t+K t) = w ⟨0,le_rfl,hH⟩ + _ + (w t-w ⟨0,le_rfl,hH⟩) +
      (Real.exp (-ν*t)*K t + _)
    linarith
  · intro t
    exact mul_nonneg (Real.exp_pos _).le (floorReflection_nonnegative M t).2

/-- Only the actual entering value, complete target and original innovation
enter this driver. The unknown regulator does not occur in its definition. -/
def supportDriver {H:ℝ} (hH:0 ≤ H) (ν x0:ℝ) (T:ℝ→ℝ)
    (hT:IntervalIntegrable T volume 0 H) (ξ:C(HorizonTime H,ℝ)) : C(HorizonTime H,ℝ) :=
  ⟨fun t ↦ x0+ξ t+ν*∫ s in (0:ℝ)..(t:ℝ),T s,by
    apply (continuous_const.add ξ.continuous).add
    apply continuous_const.mul
    exact (intervalIntegral.continuousOn_primitive_interval' hT left_mem_uIcc).comp_continuous
      continuous_subtype_val (fun t ↦ by simpa only [uIcc_of_le hH] using t.property)⟩

/-- The complete nonzero target is absorbed in the continuous driver.
Solving the resulting reflected dissipative equation proves the exact
running-supremum functional, with its minimal zero-floor correction. -/
theorem scalar_support_functional {H:ℝ} (hH:0 ≤ H) (ν:ℝ≥0)
    (x ξ:C(HorizonTime H,ℝ)) (T:ℝ→ℝ) (hT:IntervalIntegrable T volume 0 H)
    (hx:ScalarDynamics hH x ξ (fun s ↦ (ν:ℝ)*(T s-x.IccExtend hH s)))
    (hξ:ξ ⟨0,le_rfl,hH⟩=0) :
    x=decay ν (floorReflection (lift hH ν
      (supportDriver hH ν (x ⟨0,le_rfl,hH⟩) T hT ξ))) := by
  let W:=supportDriver hH ν (x ⟨0,le_rfl,hH⟩) T hT ξ
  have hW0:W ⟨0,le_rfl,hH⟩=x ⟨0,le_rfl,hH⟩ := by simp [W,supportDriver,hξ]
  let y:=decay (ν:ℝ) (floorReflection (lift hH ν W))
  have hy:=reflected_lift_nonnegative_start hH ν W (by rw [hW0];exact hx.nonnegative _)
  have hy0:y ⟨0,le_rfl,hH⟩=x ⟨0,le_rfl,hH⟩ := by
    change Real.exp (-ν*0)*floorReflection (lift hH ν W) ⟨0,le_rfl,hH⟩=_
    rw [(floorReflection_initial hH _ (by rw [lift_zero,hW0];exact hx.nonnegative _)).2,
      lift_zero,hW0]
    simp
  have hx':ScalarDynamics hH x W (fun s ↦ -(ν:ℝ)*x.IccExtend hH s) := by
    refine ⟨(by fun_prop : Continuous (fun s:ℝ ↦ -(ν:ℝ)*x.IccExtend hH s)).intervalIntegrable _ _,?_,hx.nonnegative⟩
    obtain ⟨k,hk0,hkm,hkf,hke⟩:=hx.regulator
    refine ⟨k,hk0,hkm,hkf,?_⟩
    intro t
    have hxi:IntervalIntegrable (x.IccExtend hH) volume (0:ℝ) H :=
      (x.IccExtend hH).continuous.intervalIntegrable _ _
    have hTt:=hT.mono_set (by
      rw [uIcc_of_le t.property.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2)
    have hxit:=hxi.mono_set (by
      rw [uIcc_of_le t.property.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl t.property.2)
    have he:=hke t
    simp_rw [mul_sub] at he
    rw [intervalIntegral.integral_sub (hTt.const_mul _) (hxit.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
    rw [hW0]
    change x t=x ⟨0,le_rfl,hH⟩+(∫ s in (0:ℝ)..(t:ℝ),-(ν:ℝ)*x.IccExtend hH s)+
      (x ⟨0,le_rfl,hH⟩+ξ t+(ν:ℝ)*(∫ s in (0:ℝ)..(t:ℝ),T s)-x ⟨0,le_rfl,hH⟩)+k t
    rw [intervalIntegral.integral_const_mul]
    rw [hξ] at he
    linarith
  ext t
  apply le_antisymm
  · apply scalar_same_innovation_order hH x y W _ _ hx' hy t (by rw [hy0])
    intro s _ hxy
    simp only [ContinuousMap.coe_IccExtend,Set.IccExtend_val] at *
    exact mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr ν.coe_nonneg)
  · apply scalar_same_innovation_order hH y x W _ _ hy hx' t (by rw [hy0])
    intro s _ hxy
    simp only [ContinuousMap.coe_IccExtend,Set.IccExtend_val] at *
    exact mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr ν.coe_nonneg)

end
end MindFormal.A640SharedReports
