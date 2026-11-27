import MindFormal.Tools.ReflectedOU.Consequences
import MindFormal.Tools.A695LearningValue.FoldedBrownian
set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ReflectedOU
open scoped NNReal ENNReal

/-- The same Volterra identity with the entering activity retained. -/
theorem start_lift_resolvent {H : ℝ} (hH : 0 ≤ H) (ν a : ℝ)
    (w : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    Real.exp (-ν*t) * (ContinuousMap.const (HorizonTime H) a + lift hH ν w) t +
      (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (-ν*s) *
        (ContinuousMap.const (HorizonTime H) a + lift hH ν w).IccExtend hH s) = a + w t := by
  have he := lift_resolvent hH ν w t
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (-ν*s) *
      (ContinuousMap.const (HorizonTime H) a + lift hH ν w).IccExtend hH s) =
      (1 - Real.exp (-ν*t))*a +
      (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (-ν*s) *
        (lift hH ν w).IccExtend hH s) := by
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ),
          (ν * Real.exp (-ν*s)*a + ν*Real.exp (-ν*s)*(lift hH ν w).IccExtend hH s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        simp only [ContinuousMap.IccExtend, Set.IccExtend, ContinuousMap.coe_mk, Function.comp_apply,
          ContinuousMap.add_apply, ContinuousMap.const_apply]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous (fun s : ℝ ↦ ν*Real.exp (-ν*s)*a)).intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun s : ℝ ↦ ν*Real.exp (-ν*s)*
            (lift hH ν w).IccExtend hH s)).intervalIntegrable _ _),
          intervalIntegral.integral_mul_const, decay_integral]
        simp
  rw [hi]
  change Real.exp (-ν*t)*(a+lift hH ν w t) + _ = _
  rw [mul_add]
  linarith

/-- The explicit integrating-factor reflection solves the original zero-target equation.
The physical regulator's monotonicity and floor support are proved, not assumed. -/
theorem start_reflected_lift_dynamics {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (a : ℝ) (ha : 0 ≤ a) (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) :
    ScalarDynamics hH (decay ν (floorReflection (ContinuousMap.const (HorizonTime H) a + lift hH ν w))) w
      (fun s ↦ -(ν : ℝ) * (decay ν (floorReflection (ContinuousMap.const (HorizonTime H) a + lift hH ν w))).IccExtend hH s) := by
  let M := ContinuousMap.const (HorizonTime H) a + lift hH (ν : ℝ) w
  let K := floorRegulatorCM M
  let X := decay (ν : ℝ) (floorReflection M)
  have hM0 : M ⟨0,le_rfl,hH⟩ = a := by
    change a + lift hH ν w ⟨0,le_rfl,hH⟩ = a
    rw [lift_zero, hw, add_zero]
  have hMnonneg : 0 ≤ M ⟨0,le_rfl,hH⟩ := hM0.symm ▸ ha
  have hK0 : K ⟨0,le_rfl,hH⟩ = 0 :=
    (floorReflection_initial hH M hMnonneg).1
  have hX0 : X ⟨0,le_rfl,hH⟩ = a := by
    change Real.exp (-ν*0) * floorReflection M ⟨0,le_rfl,hH⟩ = a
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
    have he := start_lift_resolvent hH (ν : ℝ) a w t
    change Real.exp (-ν*t)*M t + _ = a + w t at he
    change X t = X ⟨0, le_rfl, hH⟩ + _ + (w t-w ⟨0, le_rfl, hH⟩) + _
    rw [hX0,hw,hi]
    change Real.exp (-ν*t)*(M t+K t) = a + _ + (w t-0) +
      (Real.exp (-ν*t)*K t + _)
    linarith
  · intro t
    exact mul_nonneg (Real.exp_pos _).le (floorReflection_nonnegative M t).2

/-- Pathwise integrating-factor identity for the existing constructed scalar solver.
This is an identity of continuous paths, with the genuine minimal reflection. -/
theorem start_scalarOU_eq_reflected_lift {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (a : ℝ) (ha : 0 ≤ a) (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) :
    scalarOU hH ν 0 a w = decay ν (floorReflection (ContinuousMap.const (HorizonTime H) a + lift hH ν w)) := by
  let x := scalarOU hH ν 0 a w
  let y := decay (ν : ℝ) (floorReflection (ContinuousMap.const (HorizonTime H) a + lift hH ν w))
  have hx := scalarOU_dynamics hH ν 0 ha w
  have hy := start_reflected_lift_dynamics hH ν a ha w hw
  have hx' : ScalarDynamics hH x w (fun s ↦ -(ν : ℝ)*x.IccExtend hH s) := by
    simpa only [zero_sub,mul_neg,neg_mul] using hx
  have hx0 : x ⟨0,le_rfl,hH⟩ = a := scalarOU_initial hH ν 0 ha w
  have hy0 : y ⟨0,le_rfl,hH⟩ = a := by
    have hM : (ContinuousMap.const (HorizonTime H) a + lift hH ν w) ⟨0,le_rfl,hH⟩ = a := by
      change a + lift hH ν w ⟨0,le_rfl,hH⟩ = a
      rw [lift_zero,hw,add_zero]
    change Real.exp (-ν*0)*floorReflection (ContinuousMap.const (HorizonTime H) a + lift hH ν w)
      ⟨0,le_rfl,hH⟩ = a
    rw [(floorReflection_initial hH _ (hM.symm ▸ ha)).2,hM]
    simp
  ext t
  apply le_antisymm
  · apply scalar_same_innovation_order hH x y w _ _ hx' hy t (by rw [hx0,hy0])
    intro s _ hxy
    change -(ν : ℝ)*Set.IccExtend hH x (s : ℝ) ≤ -(ν : ℝ)*Set.IccExtend hH y (s : ℝ)
    rw [Set.IccExtend_val,Set.IccExtend_val]
    exact mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr ν.coe_nonneg)
  · apply scalar_same_innovation_order hH y x w _ _ hy hx' t (by rw [hx0,hy0])
    intro s _ hxy
    change -(ν : ℝ)*Set.IccExtend hH y (s : ℝ) ≤ -(ν : ℝ)*Set.IccExtend hH x (s : ℝ)
    rw [Set.IccExtend_val,Set.IccExtend_val]
    exact mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr ν.coe_nonneg)

end
end MindFormal.A695LearningValue
