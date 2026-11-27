import MindFormal.Tools.ReflectedLinear.Bounds
import MindFormal.Tools.ActivityConvolution

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory

/-- The nonnegative, integrable target reference is a physical scalar
equation with zero innovation and zero regulator. It is not an expectation. -/
theorem reference_dynamics {H ν x₀ : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (hx₀ : 0 ≤ x₀) (T : ℝ → ℝ) (hT : IntervalIntegrable T volume 0 H)
    (hT0 : ∀ s ∈ Icc 0 H, 0 ≤ T s) :
    ∃ m : C(HorizonTime H, ℝ),
      (∀ t, m t=expConv ν x₀ T t) ∧
      ScalarDynamics hH m 0 (fun s ↦ ν*(T s-expConv ν x₀ T s)) := by
  have hac := (expConv_integral (ν:=ν) (x₀:=x₀) hH hT).1
  let m : C(HorizonTime H, ℝ) :=
    ⟨fun t ↦ expConv ν x₀ T t,
      hac.continuousOn.comp_continuous continuous_subtype_val (fun t ↦ by
        simpa only [uIcc_of_le hH] using t.property)⟩
  have hm0 : ∀ t, 0 ≤ m t := by
    intro t
    rw [show m t=expConv ν x₀ T t from rfl,expConv_eq]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le hx₀)
      (mul_nonneg hν.le (intervalIntegral.integral_nonneg t.property.1 (fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (hT0 s ⟨hs.1,hs.2.trans t.property.2⟩))))
  refine ⟨m,fun _ ↦ rfl,?_,?_,hm0⟩
  · exact (hT.sub hac.continuousOn.intervalIntegrable).const_mul ν
  · refine ⟨0,by simp,fun _ _ _ ↦ le_rfl,fun _ _ _ _ ↦ rfl,?_⟩
    intro t
    have hh := (expConv_integral (ν:=ν) (x₀:=x₀) hH hT).2 0 t le_rfl t.property.1 t.property.2
    simpa only [ContinuousMap.zero_apply,sub_self,add_zero,m,ContinuousMap.coe_mk]
      using (sub_eq_iff_eq_add'.mp hh)

/-- Ordered entering activities and full target histories give a two-sided
reference corridor for the actual reflected equation. The only random
error is its centered original innovation. -/
theorem ordered_scalar_enclosure {H ν b : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (x lo hi w : C(HorizonTime H, ℝ)) (f flo fhi T Tlo Thi : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hl : ScalarDynamics hH lo 0 flo)
    (hu : ScalarDynamics hH hi 0 fhi)
    (hf : ∀ s : HorizonTime H, f s=ν*(T s-x s))
    (hfl : ∀ s : HorizonTime H, flo s=ν*(Tlo s-lo s))
    (hfu : ∀ s : HorizonTime H, fhi s=ν*(Thi s-hi s))
    (hstart : lo ⟨0,le_rfl,hH⟩ ≤ x ⟨0,le_rfl,hH⟩ ∧
      x ⟨0,le_rfl,hH⟩ ≤ hi ⟨0,le_rfl,hH⟩)
    (hb : 0 ≤ b) (t : HorizonTime H)
    (hT : ∀ s, s ≤ t → Tlo s ≤ T s ∧ T s ≤ Thi s)
    (hw : ∀ s, s ≤ t → |w s-w ⟨0,le_rfl,hH⟩| ≤ b) :
    lo t-2*b ≤ x t ∧ x t ≤ hi t+2*b := by
  have upper := scalar_dissipative_upper_comparison hH x hi w 0 f fhi hx hu.integrable
    hu.nonnegative (by
      obtain ⟨k,_,hm,_,he⟩ := hu.regulator
      exact ⟨k,hm,he⟩) t hb (by linarith [hstart.2]) (by simpa using hw) (by
      intro s hs hxs
      rw [hf,hfu]
      exact mul_le_mul_of_nonneg_left (by linarith [(hT s hs).2]) hν)
  have lower := scalar_dissipative_upper_comparison hH lo x 0 w flo f hl hx.integrable
    hx.nonnegative (by
      obtain ⟨k,_,hm,_,he⟩ := hx.regulator
      exact ⟨k,hm,he⟩) t hb (by linarith [hstart.1]) (by
      intro s hs
      simpa only [ContinuousMap.zero_apply,sub_self,zero_sub,abs_neg] using hw s hs) (by
      intro s hs hxs
      rw [hfl,hf]
      exact mul_le_mul_of_nonneg_left (by linarith [(hT s hs).1]) hν)
  exact ⟨by linarith,by linarith⟩

end
end MindFormal.A641Awareness
