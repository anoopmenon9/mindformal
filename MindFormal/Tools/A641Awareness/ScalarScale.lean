import MindFormal.Tools.ScalarOU

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal

def scalePath {H : ℝ} (c : ℝ) (x : C(HorizonTime H,ℝ)) : C(HorizonTime H,ℝ) :=
  ⟨fun t ↦ c*x t,by fun_prop⟩

theorem dynamics_scale {H c : ℝ} (hH : 0≤H) (hc : 0≤c)
    {x w : C(HorizonTime H,ℝ)} {f : ℝ → ℝ} (hx : ScalarDynamics hH x w f) :
    ScalarDynamics hH (scalePath c x) (scalePath c w) (fun t ↦ c*f t) := by
  obtain ⟨k,hk0,hkm,hkf,hke⟩ := hx.regulator
  refine ⟨hx.integrable.const_mul c,⟨scalePath c k,?_,?_,?_,?_⟩,?_⟩
  · change c*k ⟨0,le_rfl,hH⟩=0
    rw [hk0,mul_zero]
  · intro a b hab
    exact mul_le_mul_of_nonneg_left (hkm hab) hc
  · intro a b hab hp
    change c*k a=c*k b
    congr 1
    apply hkf a b hab
    intro t ht
    have hh := hp t ht
    change 0<c*x t at hh
    nlinarith
  · intro t
    change c*x t=c*x ⟨0,le_rfl,hH⟩+(∫ s in (0:ℝ)..(t:ℝ),c*f s)+
      (c*w t-c*w ⟨0,le_rfl,hH⟩)+c*k t
    rw [intervalIntegral.integral_const_mul,hke t]
    ring
  · exact fun t ↦ mul_nonneg hc (hx.nonnegative t)

/-- Positive homogeneity retains the minimal floor push. -/
theorem scalarOU_zero_scale {H c : ℝ} (hH : 0≤H) (ν : ℝ≥0) (hc : 0≤c)
    (w : C(HorizonTime H,ℝ)) :
    scalarOU hH ν 0 0 (scalePath c w)=scalePath c (scalarOU hH ν 0 0 w) := by
  let x := scalarOU hH ν 0 0 w
  let y := scalarOU hH ν 0 0 (scalePath c w)
  let z := scalePath c x
  let f := fun t ↦ (ν:ℝ)*(0-x.IccExtend hH t)
  let g := fun t ↦ (ν:ℝ)*(0-y.IccExtend hH t)
  have hx := scalarOU_dynamics hH ν 0 (le_rfl : (0:ℝ)≤0) w
  have hy := scalarOU_dynamics hH ν 0 (le_rfl : (0:ℝ)≤0) (scalePath c w)
  have hz := dynamics_scale hH hc hx
  have hstart : y ⟨0,le_rfl,hH⟩=z ⟨0,le_rfl,hH⟩ := by
    simp only [y,z,scalePath,ContinuousMap.coe_mk,x,scalarOU_initial hH ν 0 le_rfl,mul_zero]
  ext t
  apply le_antisymm
  · exact scalar_same_innovation_order hH y z (scalePath c w) g (fun s ↦ c*f s) hy hz t
      hstart.le (fun s _ hsy ↦ by
        change (ν:ℝ)*(0-y.IccExtend hH s)≤c*((ν:ℝ)*(0-x.IccExtend hH s))
        rw [show y.IccExtend hH s=y s from Set.IccExtend_val hH y s,
          show x.IccExtend hH s=x s from Set.IccExtend_val hH x s]
        change c*x s≤y s at hsy
        nlinarith [mul_le_mul_of_nonneg_left hsy ν.coe_nonneg])
  · exact scalar_same_innovation_order hH z y (scalePath c w) (fun s ↦ c*f s) g hz hy t
      hstart.ge (fun s _ hsy ↦ by
        change c*((ν:ℝ)*(0-x.IccExtend hH s))≤(ν:ℝ)*(0-y.IccExtend hH s)
        rw [show y.IccExtend hH s=y s from Set.IccExtend_val hH y s,
          show x.IccExtend hH s=x s from Set.IccExtend_val hH x s]
        change y s≤c*x s at hsy
        nlinarith [mul_le_mul_of_nonneg_left hsy ν.coe_nonneg])

theorem scalarOU_start_mono {H a b : ℝ} (hH : 0≤H) (ν : ℝ≥0)
    (ha : 0≤a) (hab : a≤b) (w : C(HorizonTime H,ℝ)) (t : HorizonTime H) :
    scalarOU hH ν 0 a w t≤scalarOU hH ν 0 b w t := by
  let x := scalarOU hH ν 0 a w
  let y := scalarOU hH ν 0 b w
  exact scalar_same_innovation_order hH x y w _ _
    (scalarOU_dynamics hH ν 0 ha w) (scalarOU_dynamics hH ν 0 (ha.trans hab) w) t
    (by simpa only [x,y,scalarOU_initial hH ν 0 ha,
      scalarOU_initial hH ν 0 (ha.trans hab)] using hab)
    (fun s _ hxy ↦ by
      rw [show x.IccExtend hH s=x s from Set.IccExtend_val hH x s,
        show y.IccExtend hH s=y s from Set.IccExtend_val hH y s]
      exact mul_le_mul_of_nonneg_left (by linarith) ν.coe_nonneg)

end
end MindFormal.A641Awareness
