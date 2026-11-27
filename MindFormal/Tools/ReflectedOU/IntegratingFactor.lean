import MindFormal.Tools.ReflectedOU.Exponential
set_option linter.style.header false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory
open scoped NNReal

theorem decay_integral (ν a b : ℝ) :
    (∫ s in a..b, ν * Real.exp (-ν*s)) = Real.exp (-ν*a) - Real.exp (-ν*b) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ -Real.exp (-ν*r))
      (ν * Real.exp (-ν*s)) s := by
    have hd := (((hasDerivAt_id s).const_mul (-ν)).exp.neg)
    change HasDerivAt (fun r : ℝ ↦ -Real.exp (-ν*r)) _ s at hd
    apply hd.congr_deriv
    dsimp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous (fun s : ℝ ↦ ν * Real.exp (-ν*s))).intervalIntegrable a b)
  linarith

def decay {H : ℝ} (ν : ℝ) (f : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ Real.exp (-ν*t) * f t, by fun_prop⟩

/-- Recover the physical regulator from the integrating-factor regulator. -/
def lowerRegulator {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (k : C(HorizonTime H, ℝ)) :
    C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ decay ν k t + ∫ s in (0 : ℝ)..(t : ℝ), ν * (decay ν k).IccExtend hH s,
    (decay ν k).continuous.add
      ((intervalIntegral.continuous_primitive (fun a b ↦
        (continuous_const.mul ((decay ν k).IccExtend hH).continuous).intervalIntegrable a b)
        (a := (0 : ℝ))).comp continuous_subtype_val)⟩

theorem lowerRegulator_difference {H : ℝ} (hH : 0 ≤ H) (ν : ℝ)
    (k : C(HorizonTime H, ℝ)) (a b : HorizonTime H) :
    lowerRegulator hH ν k b - lowerRegulator hH ν k a =
      decay ν k b - decay ν k a +
        ∫ s in (a : ℝ)..(b : ℝ), ν * (decay ν k).IccExtend hH s := by
  have hc : Continuous (fun s : ℝ ↦ ν * (decay ν k).IccExtend hH s) := by fun_prop
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (a : ℝ))
    (hc.intervalIntegrable (μ := volume) (a : ℝ) (b : ℝ))
  change (decay ν k b + _) - (decay ν k a + _) = _
  linarith

theorem lowerRegulator_monotone {H : ℝ} (hH : 0 ≤ H) {ν : ℝ} (hν : 0 ≤ ν)
    (k : C(HorizonTime H, ℝ)) (hk : Monotone k) : Monotone (lowerRegulator hH ν k) := by
  intro a b hab
  have hc : Continuous (fun s : ℝ ↦ ν * (decay ν k).IccExtend hH s) := by fun_prop
  have hc' : Continuous (fun s : ℝ ↦ ν * Real.exp (-ν*s) * k a) := by fun_prop
  have hi : (∫ s in (a : ℝ)..(b : ℝ), ν * Real.exp (-ν*s) * k a) ≤
      ∫ s in (a : ℝ)..(b : ℝ), ν * (decay ν k).IccExtend hH s := by
    apply intervalIntegral.integral_mono_on hab
      (hc'.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro s hs
    let r : HorizonTime H := ⟨s,a.property.1.trans hs.1,hs.2.trans b.property.2⟩
    rw [show (decay ν k).IccExtend hH s = decay ν k r from
      Set.IccExtend_val hH (decay ν k) r]
    change ν * Real.exp (-ν*s) * k a ≤ ν * (Real.exp (-ν*s)*k r)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk hs.1) (mul_nonneg hν (Real.exp_pos _).le)
  rw [intervalIntegral.integral_mul_const, decay_integral] at hi
  have hm := mul_le_mul_of_nonneg_left (hk hab) (Real.exp_pos (-ν*(b : ℝ))).le
  have hd := lowerRegulator_difference hH ν k a b
  change lowerRegulator hH ν k b - lowerRegulator hH ν k a =
    Real.exp (-ν*b)*k b - Real.exp (-ν*a)*k a +
      (∫ s in (a : ℝ)..(b : ℝ), ν * (decay ν k).IccExtend hH s) at hd
  nlinarith

theorem lowerRegulator_flat {H : ℝ} (hH : 0 ≤ H) (ν : ℝ)
    (k : C(HorizonTime H, ℝ)) (a b : HorizonTime H) (hab : a ≤ b)
    (hk : ∀ r ∈ Icc a b, k r = k a) :
    lowerRegulator hH ν k a = lowerRegulator hH ν k b := by
  have hi : (∫ s in (a : ℝ)..(b : ℝ), ν * (decay ν k).IccExtend hH s) =
      (Real.exp (-ν*a)-Real.exp (-ν*b))*k a := by
    calc
      _ = ∫ s in (a : ℝ)..(b : ℝ), ν * Real.exp (-ν*s)*k a := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (show (a : ℝ) ≤ b from hab)] at hs
        let r : HorizonTime H := ⟨s,a.property.1.trans hs.1,hs.2.trans b.property.2⟩
        change ν * (decay ν k).IccExtend hH s = _
        rw [show (decay ν k).IccExtend hH s = decay ν k r from
          Set.IccExtend_val hH (decay ν k) r]
        change ν * (Real.exp (-ν*s)*k r) = ν * Real.exp (-ν*s)*k a
        rw [hk r hs]
        ring
      _ = _ := by rw [intervalIntegral.integral_mul_const, decay_integral]
  have hd := lowerRegulator_difference hH ν k a b
  rw [hi] at hd
  change lowerRegulator hH ν k b - lowerRegulator hH ν k a =
    Real.exp (-ν*b)*k b - Real.exp (-ν*a)*k a +
      (Real.exp (-ν*a)-Real.exp (-ν*b))*k a at hd
  rw [hk b ⟨hab,le_rfl⟩] at hd
  linarith

/-- The explicit integrating-factor reflection solves the original zero-target equation.
The physical regulator's monotonicity and floor support are proved, not assumed. -/
theorem reflected_lift_dynamics {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) :
    ScalarDynamics hH (decay ν (floorReflection (lift hH ν w))) w
      (fun s ↦ -(ν : ℝ) * (decay ν (floorReflection (lift hH ν w))).IccExtend hH s) := by
  let M := lift hH (ν : ℝ) w
  let K := floorRegulatorCM M
  let X := decay (ν : ℝ) (floorReflection M)
  have hM0 : M ⟨0,le_rfl,hH⟩ = 0 := (lift_zero hH ν w).trans hw
  have hK0 : K ⟨0,le_rfl,hH⟩ = 0 :=
    (floorReflection_initial hH M hM0.ge).1
  have hX0 : X ⟨0,le_rfl,hH⟩ = 0 := by
    change Real.exp (-ν*0) * floorReflection M ⟨0,le_rfl,hH⟩ = 0
    rw [(floorReflection_initial hH M hM0.ge).2,hM0,mul_zero]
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
    rw [hX0,hw,hi]
    change Real.exp (-ν*t)*(M t+K t) = 0 + _ + (w t-0) +
      (Real.exp (-ν*t)*K t + _)
    linarith
  · intro t
    exact mul_nonneg (Real.exp_pos _).le (floorReflection_nonnegative M t).2

/-- Pathwise integrating-factor identity for the existing constructed scalar solver.
This is an identity of continuous paths, with the genuine minimal reflection. -/
theorem scalarOU_eq_reflected_lift {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) :
    scalarOU hH ν 0 0 w = decay ν (floorReflection (lift hH ν w)) := by
  let x := scalarOU hH ν 0 0 w
  let y := decay (ν : ℝ) (floorReflection (lift hH ν w))
  have hx := scalarOU_dynamics hH ν 0 (le_refl 0) w
  have hy := reflected_lift_dynamics hH ν w hw
  have hx' : ScalarDynamics hH x w (fun s ↦ -(ν : ℝ)*x.IccExtend hH s) := by
    simpa only [zero_sub,mul_neg,neg_mul] using hx
  have hx0 : x ⟨0,le_rfl,hH⟩ = 0 := scalarOU_initial hH ν 0 (le_refl 0) w
  have hy0 : y ⟨0,le_rfl,hH⟩ = 0 := by
    change Real.exp (-ν*0)*floorReflection (lift hH ν w) ⟨0,le_rfl,hH⟩ = 0
    rw [(floorReflection_initial hH _ (by rw [lift_zero,hw])).2,lift_zero,hw,mul_zero]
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
end MindFormal.ReflectedOU
