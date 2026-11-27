import MindFormal.Tools.ReflectedOU.IntegratingFactor

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ReflectedOU
open scoped NNReal

/-- The integrating-factor reflection also retains an arbitrary
nonnegative entering coordinate. Its original centered driver and minimal
physical floor regulator are derived explicitly. -/
theorem initial_reflected_lift_dynamics {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (w : C(HorizonTime H, ℝ)) (hw : 0 ≤ w ⟨0, le_rfl, hH⟩) :
    ScalarDynamics hH (decay ν (floorReflection (lift hH ν w))) w
      (fun s ↦ -(ν : ℝ) * (decay ν (floorReflection (lift hH ν w))).IccExtend hH s) := by
  let M := lift hH (ν : ℝ) w
  let K := floorRegulatorCM M
  let X := decay (ν : ℝ) (floorReflection M)
  have hM0 : M ⟨0,le_rfl,hH⟩ = w ⟨0,le_rfl,hH⟩ := lift_zero hH ν w
  have hK0 : K ⟨0,le_rfl,hH⟩ = 0 :=
    (floorReflection_initial hH M (hM0.symm ▸ hw)).1
  have hX0 : X ⟨0,le_rfl,hH⟩ = w ⟨0,le_rfl,hH⟩ := by
    change Real.exp (-ν*0) * floorReflection M ⟨0,le_rfl,hH⟩ = w ⟨0,le_rfl,hH⟩
    rw [(floorReflection_initial hH M (hM0.symm ▸ hw)).2,hM0]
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


end
end MindFormal.A695LearningValue
