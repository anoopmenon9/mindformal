import MindFormal.Chapters.Ch07Concepts.FeatureWidthNoise
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.FeatureWidth
noncomputable section
open Set MeasureTheory
open scoped NNReal
open ReflectedOU

def base {H : ℝ} (ν target start : ℝ) : C(HorizonTime H,ℝ) :=
  ⟨fun t ↦ start+target*(Real.exp (ν*t)-1),by fun_prop⟩

theorem base_decay {H : ℝ} (ν target start : ℝ) (t : HorizonTime H) :
    Real.exp (-ν*t)*base ν target start t = referenceActivity ν target start t := by
  have he : Real.exp (-ν*t)*Real.exp (ν*t) = 1 := by
    rw [← Real.exp_add]; simp [neg_mul]
  change Real.exp (-ν*t)*(start+target*(Real.exp (ν*t)-1)) = _
  unfold referenceActivity
  calc
    _ = (Real.exp (-ν*t)*Real.exp (ν*t))*target + (start-target)*Real.exp (-ν*t) := by ring
    _ = _ := by rw [he,one_mul]

def reflectedPath {H : ℝ} (hH : 0 ≤ H) (ν : ℝ) (target start : ℝ)
    (w : C(HorizonTime H,ℝ)) : C(HorizonTime H,ℝ) :=
  decay ν (floorReflection (base ν target start + lift hH ν w))

/-- Integrating-factor reflection for the original held-target equation.
The physical minimal regulator is constructed from the weighted regulator. -/
theorem reflectedPath_dynamics {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (target : ℝ) (hs : 0 ≤ start) (w : C(HorizonTime H,ℝ))
    (hw : w ⟨0,le_rfl,hH⟩ = 0) :
    ScalarDynamics hH (reflectedPath hH ν target start w) w
      (fun s ↦ ν*(target-(reflectedPath hH ν target start w).IccExtend hH s)) := by
  let M := lift hH (ν : ℝ) w
  let F := base (ν : ℝ) target start + M
  let K := floorRegulatorCM F
  let X := reflectedPath hH (ν : ℝ) target start w
  have hF0 : F ⟨0,le_rfl,hH⟩ = start := by
    change (start+target*(Real.exp ((ν : ℝ)*0)-1))+lift hH ν w ⟨0,le_rfl,hH⟩ = start
    rw [lift_zero,hw]; simp
  have hK0 : K ⟨0,le_rfl,hH⟩ = 0 := (floorReflection_initial hH F (hs.trans hF0.ge)).1
  have hX0 : X ⟨0,le_rfl,hH⟩ = start := by
    change Real.exp (-(ν : ℝ)*0)*floorReflection F ⟨0,le_rfl,hH⟩ = start
    rw [(floorReflection_initial hH F (hs.trans hF0.ge)).2,hF0]; simp
  have hX (t : HorizonTime H) : X t = referenceActivity ν target start t +
      Real.exp (-ν*t)*M t+decay ν K t := by
    change Real.exp (-ν*t)*((base ν target start t+M t)+K t) = _
    rw [mul_add,mul_add,base_decay]
    rfl
  have hc : Continuous (fun s : ℝ ↦ (ν : ℝ)*(target-X.IccExtend hH s)) := by fun_prop
  refine ⟨hc.intervalIntegrable _ _,⟨lowerRegulator hH ν K,?_,
    lowerRegulator_monotone hH ν.coe_nonneg K (floorRegulator_monotone F),?_,?_⟩,?_⟩
  · simp [lowerRegulator,decay,hK0]
  · intro a b hab hp
    apply lowerRegulator_flat hH ν K a b hab
    have he : K a = K b := floorRegulator_flat F a b hab (by
      intro r hr
      have hh := hp r hr
      change 0 < Real.exp (-ν*r)*floorReflection F r at hh
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hh)
    intro r hr
    exact le_antisymm ((floorRegulator_monotone F hr.2).trans_eq he.symm)
      (floorRegulator_monotone F hr.1)
  · intro t
    have href : (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ)*(target-referenceActivity ν target start s)) =
        referenceActivity ν target start t-start := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ referenceActivity_solves ν target start s)
        ((by unfold referenceActivity; fun_prop : Continuous (fun s : ℝ ↦
          (ν : ℝ)*(target-referenceActivity ν target start s))).intervalIntegrable 0 (t : ℝ))
      simpa only [referenceActivity_zero] using hi
    have hi : (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ)*(target-X.IccExtend hH s)) =
        referenceActivity ν target start t-start -
          (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ)*Real.exp (-ν*s)*M.IccExtend hH s) -
          (∫ s in (0 : ℝ)..(t : ℝ), (ν : ℝ)*(decay ν K).IccExtend hH s) := by
      calc
        _ = ∫ s in (0 : ℝ)..(t : ℝ),
            ((ν : ℝ)*(target-referenceActivity ν target start s) -
            (ν : ℝ)*Real.exp (-ν*s)*M.IccExtend hH s) -
            (ν : ℝ)*(decay ν K).IccExtend hH s := by
          apply intervalIntegral.integral_congr
          intro s hs'
          rw [uIcc_of_le t.property.1] at hs'
          let r : HorizonTime H := ⟨s,hs'.1,hs'.2.trans t.property.2⟩
          dsimp only
          rw [show X.IccExtend hH s = X r from Set.IccExtend_val hH X r,
            show M.IccExtend hH s = M r from Set.IccExtend_val hH M r,
            show (decay ν K).IccExtend hH s = decay ν K r from Set.IccExtend_val hH (decay ν K) r,
            hX r]
          ring
        _ = _ := by
          rw [intervalIntegral.integral_sub
            ((by unfold referenceActivity; fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_sub
            ((by unfold referenceActivity; fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),href]
    have he := lift_resolvent hH (ν : ℝ) w t
    change Real.exp (-ν*t)*M t+_ = w t at he
    change X t = X ⟨0,le_rfl,hH⟩ + _ + (w t-w ⟨0,le_rfl,hH⟩) + lowerRegulator hH ν K t
    rw [hX0,hw,hi,hX t]
    change _ = _ + _ + _ + (decay ν K t+_)
    linarith
  · intro t
    exact mul_nonneg (Real.exp_pos _).le (floorReflection_nonnegative F t).2

/-- Identification with the original constructed reflected scalar solver. -/
theorem scalarOU_reflection {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (target : ℝ) (hs : 0 ≤ start) (w : C(HorizonTime H,ℝ))
    (hw : w ⟨0,le_rfl,hH⟩ = 0) :
    scalarOU hH ν target start w = reflectedPath hH ν target start w := by
  let x := scalarOU hH ν target start w
  let y := reflectedPath hH (ν : ℝ) target start w
  have hx := scalarOU_dynamics hH ν target hs w
  have hy := reflectedPath_dynamics hH ν target hs w hw
  have hy0 : y ⟨0,le_rfl,hH⟩ = start := by
    have hF0 : ((base ν target start : C(HorizonTime H,ℝ)) + lift hH ν w) ⟨0,le_rfl,hH⟩ = start := by
      simp [base,lift_zero,hw]
    change Real.exp (-(ν : ℝ)*0)*floorReflection _ ⟨0,le_rfl,hH⟩ = start
    rw [(floorReflection_initial hH _ (hs.trans hF0.ge)).2,hF0]; simp
  have h0 : x ⟨0,le_rfl,hH⟩ = y ⟨0,le_rfl,hH⟩ := (scalarOU_initial hH ν target hs w).trans hy0.symm
  ext t
  apply le_antisymm
  · apply scalar_same_innovation_order hH x y w _ _ hx hy t h0.le
    intro s _ hxy
    change (ν : ℝ)*(target-x.IccExtend hH s) ≤ ν*(target-y.IccExtend hH s)
    rw [show x.IccExtend hH s = x s from Set.IccExtend_val hH x s,
      show y.IccExtend hH s = y s from Set.IccExtend_val hH y s]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy target) ν.coe_nonneg
  · apply scalar_same_innovation_order hH y x w _ _ hy hx t h0.symm.le
    intro s _ hxy
    change (ν : ℝ)*(target-y.IccExtend hH s) ≤ ν*(target-x.IccExtend hH s)
    rw [show x.IccExtend hH s = x s from Set.IccExtend_val hH x s,
      show y.IccExtend hH s = y s from Set.IccExtend_val hH y s]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hxy target) ν.coe_nonneg

/-- The weighted original innovation controls the physical scalar path by 2b.
The nonnegative deterministic base needs no reflection. -/
theorem weighted_reflection_comparison {H start target b : ℝ} (hH : 0 ≤ H)
    (ν : ℝ≥0) (hs : 0 ≤ start) (hT : 0 ≤ target)
    (w : C(HorizonTime H,ℝ)) (hw0 : w ⟨0,le_rfl,hH⟩ = 0)
    (t : HorizonTime H) (hb : 0 ≤ b)
    (hw : ∀ s, s ≤ t → |lift hH ν w s| ≤ b) :
    |scalarOU hH ν target start w t-referenceActivity ν target start t| ≤ 2*b := by
  rw [scalarOU_reflection hH ν target hs w hw0]
  let A : C(HorizonTime H,ℝ) := base ν target start
  have hA (s : HorizonTime H) : 0 ≤ A s := by
    change 0 ≤ start+target*(Real.exp (ν*s)-1)
    exact add_nonneg hs (mul_nonneg hT (sub_nonneg.mpr (Real.one_le_exp_iff.mpr
      (mul_nonneg ν.coe_nonneg s.property.1))))
  have hreg : floorRegulator A t = 0 := by
    apply le_antisymm _ (floorReflection_nonnegative A t).1
    exact floorRegulator_le A t le_rfl (fun s _ ↦ neg_nonpos.mpr (hA s))
  have hf := floorReflection_error (A+lift hH ν w) A t hb (by
    intro s hs'
    simpa only [ContinuousMap.add_apply,add_sub_cancel_left] using hw s hs')
  have hbase : floorReflection A t = A t := by
    change A t+floorRegulator A t = A t
    rw [hreg,add_zero]
  rw [hbase] at hf
  have he : Real.exp (-(ν : ℝ)*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ν.coe_nonneg) t.property.1)
  change |Real.exp (-ν*t)*floorReflection (A+lift hH ν w) t-referenceActivity ν target start t| ≤ _
  rw [← base_decay (ν : ℝ) target start t,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans
    (by nlinarith)

end
end MindFormal.FeatureWidth
