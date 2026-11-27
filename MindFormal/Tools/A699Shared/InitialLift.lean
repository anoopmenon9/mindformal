import MindFormal.Tools.A699Shared.HeldGeometry
import MindFormal.Tools.ReflectedOU.IntegratingFactor
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ReflectedOU
open scoped NNReal ENNReal

/-- Integrating-factor reflection with any nonnegative entering driver
value. Unlike the zero-start specialization, this retains the entering
activity in the same regulator construction. -/
theorem reflected_lift_dynamics_start {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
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
theorem lift_add_constant {H : ℝ} (hH : 0 ≤ H) (ν c : ℝ)
    (w : C(HorizonTime H, ℝ)) :
    lift hH ν (w + ContinuousMap.const _ c) = lift hH ν w + ContinuousMap.const _ c := by
  ext t
  have h1 : Continuous (fun s ↦ ν * Real.exp (ν * s) * w.IccExtend hH s) := by fun_prop
  have h2 : Continuous (fun s ↦ ν * Real.exp (ν * s) * c) := by fun_prop
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) *
      (w + ContinuousMap.const _ c).IccExtend hH s) =
      (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν * s) * w.IccExtend hH s) +
      (c * Real.exp (ν * t) - c) := by
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ),
          ν * Real.exp (ν * s) * w.IccExtend hH s + ν * Real.exp (ν * s) * c := by
        apply intervalIntegral.integral_congr
        intro s _
        change ν * Real.exp (ν * s) * (w.IccExtend hH s + c) = _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
        congr 1
        have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ c * Real.exp (ν * s))
            (ν * Real.exp (ν * s) * c) s := by
          convert (((hasDerivAt_id s).const_mul ν).exp).const_mul c using 1
          · rfl
          · dsimp only [id]
            ring
        have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
          (h2.intervalIntegrable 0 (t : ℝ))
        simpa only [mul_zero, Real.exp_zero, mul_one] using he
  change Real.exp (ν * t) * (w t + c) - _ =
    (Real.exp (ν * t) * w t - _) + c
  rw [hi]
  ring

theorem floorReflection_add_constant {H : ℝ} (f : C(HorizonTime H, ℝ))
    {c : ℝ} (hc : 0 ≤ c) (t : HorizonTime H) :
    floorReflection (f + ContinuousMap.const _ c) t = max (f t + c) (floorReflection f t) := by
  let j := floorRegulator (f + ContinuousMap.const _ c) t
  let k := floorRegulator f t
  have hj : 0 ≤ j := (floorReflection_nonnegative (f + ContinuousMap.const _ c) t).1
  have hk : k ≤ j + c := by
    apply floorRegulator_le f t (add_nonneg hj hc)
    intro s hst
    have h := (le_max_left _ _).trans
      (floorRegulator_ge (f + ContinuousMap.const _ c) s t hst)
    change -(f s + c) ≤ j at h
    linarith
  have hjk : j ≤ max 0 (k - c) := by
    apply floorRegulator_le _ t (le_max_left _ _)
    intro s hst
    have h := (le_max_left _ _).trans (floorRegulator_ge f s t hst)
    change -(f s + c) ≤ _
    have hh : -f s - c ≤ k - c := sub_le_sub_right h c
    linarith [le_max_right (0 : ℝ) (k - c)]
  have he : j = max 0 (k - c) := le_antisymm hjk (max_le hj (by linarith))
  change f t + c + j = max (f t + c) (f t + k)
  rw [he]
  by_cases h : c ≤ k
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right (by linarith)]
    ring
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), max_eq_left (by linarith)]
    ring

/-- The reflected OU solver at any nonnegative start is the decay of
the same integrating-factor path reflected from that start. The physical
regulator is derived by the general initial-value construction above. -/
theorem scalarOU_initial_lift {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (hs : 0 ≤ start) (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0) :
    scalarOU hH ν 0 start w =
      decay ν (floorReflection (lift hH ν w + ContinuousMap.const _ start)) := by
  let v := w + ContinuousMap.const _ start
  have hv0 : v ⟨0, le_rfl, hH⟩ = start := by change w _ + start = start; rw [hw, zero_add]
  let X := decay ν (floorReflection (lift hH ν v))
  have hd := reflected_lift_dynamics_start hH ν v (by rw [hv0]; exact hs)
  have hd' : ScalarDynamics hH X w (fun s ↦ ν * (0 - X.IccExtend hH s)) := by
    obtain ⟨hi, ⟨k, hk0, hkm, hkf, he⟩, hn⟩ := hd
    refine ⟨by simpa only [zero_sub, mul_neg, neg_mul] using hi,
      ⟨k, hk0, hkm, hkf, ?_⟩, hn⟩
    intro t
    have h := he t
    change X t = X ⟨0, le_rfl, hH⟩ + _ + ((w t + start) - (w _ + start)) + k t at h
    simpa only [zero_sub, mul_neg, neg_mul, add_sub_add_right_eq_sub] using h
  have hx0 : X ⟨0, le_rfl, hH⟩ = start := by
    have hl : lift hH (ν : ℝ) v ⟨0, le_rfl, hH⟩ = start :=
      (lift_zero hH ν v).trans hv0
    change Real.exp (-(ν : ℝ) * 0) * floorReflection (lift hH ν v) _ = start
    rw [(floorReflection_initial hH _ (hl.symm ▸ hs)).2, hl]
    simp
  have he := held_scalar_eq hH ν 0 hs X w hd' hx0
  rw [← he]
  dsimp only [X, v]
  rw [lift_add_constant]

/-- At every time the nonzero-start endpoint is either the ordinary
Gaussian OU endpoint or the zero-start reflected endpoint. This exact
pathwise decomposition is useful for atom exclusion; no law is assumed. -/
theorem scalarOU_initial_alternatives {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (hs : 0 ≤ start) (w : C(HorizonTime H, ℝ)) (hw : w ⟨0, le_rfl, hH⟩ = 0)
    (t : HorizonTime H) :
    scalarOU hH ν 0 start w t = Real.exp (-(ν : ℝ) * t) * (lift hH ν w t + start) ∨
      scalarOU hH ν 0 start w t = scalarOU hH ν 0 0 w t := by
  rw [scalarOU_initial_lift hH ν hs w hw, scalarOU_eq_reflected_lift hH ν w hw]
  dsimp only [decay, ContinuousMap.coe_mk]
  rw [floorReflection_add_constant _ hs]
  rcases le_total (lift hH ν w t + start) (floorReflection (lift hH ν w) t) with h | h
  · exact Or.inr (by rw [max_eq_right h])
  · exact Or.inl (by rw [max_eq_left h])

end
end MindFormal.A699Shared
