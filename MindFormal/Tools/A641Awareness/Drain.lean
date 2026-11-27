import MindFormal.Tools.ScalarRestart

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory

/-- A bounded initial activity can be drained in one unit of time by a
uniform tube around a descending driver. The actual minimal reflecting
push is retained in ScalarDynamics. Only the universal upper drift bound
is used, so focus changes and every moving writer remain admissible. -/
theorem scalar_drain (x w : C(HorizonTime 1,ℝ)) (f : ℝ → ℝ)
    (hx : ScalarDynamics (by norm_num : (0:ℝ) ≤ 1) x w f)
    (R K b : ℝ) (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hstart : x ⟨0,by norm_num⟩ ≤ R)
    (hforce : ∀ t : HorizonTime 1,f t ≤ K)
    (htube : ∀ t : HorizonTime 1,|(w t-w ⟨0,by norm_num⟩)+(R+K)*t| ≤ b) :
    x ⟨1,by norm_num⟩ ≤ 2*b := by
  let y : C(HorizonTime 1,ℝ) := ⟨fun t ↦ R*(1-t),by fun_prop⟩
  let v : C(HorizonTime 1,ℝ) := ⟨fun t ↦ -(R+K)*t,by fun_prop⟩
  have hy : ∀ t,0 ≤ y t := fun t ↦ mul_nonneg hR (sub_nonneg.mpr t.property.2)
  have he : ∃ k : C(HorizonTime 1,ℝ),Monotone k ∧ ∀ t,
      y t=y ⟨0,by norm_num⟩+(∫ s in (0:ℝ)..(t:ℝ),K)+
        (v t-v ⟨0,by norm_num⟩)+k t := by
    refine ⟨0,fun _ _ _ ↦ le_rfl,fun t ↦ ?_⟩
    simp only [y,v,ContinuousMap.coe_mk,ContinuousMap.zero_apply,
      intervalIntegral.integral_const,sub_zero,mul_zero,add_zero,
      smul_eq_mul]
    ring
  have hh := scalar_dissipative_upper_comparison (by norm_num : (0:ℝ) ≤ 1)
    x y w v f (fun _ ↦ K) hx intervalIntegrable_const hy he
    ⟨1,by norm_num⟩ hb (by change x _-R*(1-0) ≤ b; nlinarith)
    (fun s _ ↦ by
      change |(w s-w ⟨0,by norm_num⟩)-(-(R+K)*s-(-(R+K)*0))| ≤ b
      convert htube s using 1
      congr 1
      ring) (fun s _ _ ↦ hforce s)
  simpa only [y,ContinuousMap.coe_mk,sub_self,mul_zero,sub_zero] using hh

theorem scalar_drain_duration {H : ℝ} (hH : 0 < H)
    (x w : C(HorizonTime H,ℝ)) (f : ℝ → ℝ) (hx : ScalarDynamics hH.le x w f)
    (R K b : ℝ) (hR : 0 ≤ R) (hb : 0 ≤ b)
    (hstart : x ⟨0,le_rfl,hH.le⟩ ≤ R)
    (hforce : ∀ t : HorizonTime H,f t ≤ K)
    (htube : ∀ t : HorizonTime H,
      |(w t-w ⟨0,le_rfl,hH.le⟩)+(R/H+K)*t| ≤ b) :
    x ⟨H,hH.le,le_rfl⟩ ≤ 2*b := by
  let y : C(HorizonTime H,ℝ) := ⟨fun t ↦ R*(1-t/H),by fun_prop⟩
  let v : C(HorizonTime H,ℝ) := ⟨fun t ↦ -(R/H+K)*t,by fun_prop⟩
  have hy : ∀ t,0 ≤ y t := fun t ↦ mul_nonneg hR
    (sub_nonneg.mpr ((div_le_one hH).mpr t.property.2))
  have he : ∃ k : C(HorizonTime H,ℝ),Monotone k ∧ ∀ t,
      y t=y ⟨0,le_rfl,hH.le⟩+(∫ s in (0:ℝ)..(t:ℝ),K)+
        (v t-v ⟨0,le_rfl,hH.le⟩)+k t := by
    refine ⟨0,fun _ _ _ ↦ le_rfl,fun t ↦ ?_⟩
    simp only [y,v,ContinuousMap.coe_mk,ContinuousMap.zero_apply,
      intervalIntegral.integral_const,sub_zero,mul_zero,add_zero,
      smul_eq_mul,zero_div]
    ring
  have hh := scalar_dissipative_upper_comparison hH.le x y w v f (fun _ ↦ K)
    hx intervalIntegrable_const hy he ⟨H,hH.le,le_rfl⟩ hb
    (by change x _-R*(1-0/H) ≤ b;simp only [zero_div,sub_zero,mul_one];linarith)
    (fun s _ ↦ by
      change |(w s-w _)-(-(R/H+K)*s-(-(R/H+K)*0))| ≤ b
      convert htube s using 1
      congr 1
      ring) (fun s _ _ ↦ hforce s)
  simpa only [y,ContinuousMap.coe_mk,div_self hH.ne',sub_self,mul_zero,sub_zero] using hh

/-- Deterministic time translation of the same physical equation. The
integer block is one unit long, with the literal original innovation
increments; no stochastic restart theorem is assumed. -/
theorem scalar_drain_shift {H : ℝ} (hH : 0 ≤ H)
    (x w : C(HorizonTime H,ℝ)) (f : ℝ → ℝ) (hx : ScalarDynamics hH x w f)
    (c : HorizonTime H) (hunit : H-c=1)
    (R K b : ℝ) (hR : 0 ≤ R) (hb : 0 ≤ b) (hstart : x c ≤ R)
    (hforce : ∀ t : HorizonTime H,f t ≤ K)
    (htube : ∀ t : HorizonTime (H-c),
      |(w (shiftTime c t)-w c)+(R+K)*t| ≤ b) :
    x ⟨H,hH,le_rfl⟩ ≤ 2*b := by
  have hpos : 0 < H-c := by rw [hunit];norm_num
  have hz : shiftTime c ⟨0,le_rfl,hpos.le⟩=c := by
    apply Subtype.ext
    change (c:ℝ)+0=c
    ring
  have hend : shiftTime c ⟨H-c,hpos.le,le_rfl⟩=⟨H,hH,le_rfl⟩ := by
    apply Subtype.ext
    change (c:ℝ)+(H-c)=H
    ring
  have hh := scalar_drain_duration hpos (shiftPath c x) (shiftPath c w)
    (fun t ↦ f (c+t)) (hx.shift c) R K b hR hb
    (by change x (shiftTime c _) ≤ R;rw [hz];exact hstart)
    (fun t ↦ hforce (shiftTime c t)) (fun t ↦ by
      change |(w (shiftTime c t)-w (shiftTime c _))+(R/(H-c)+K)*t| ≤ b
      have hdiv : R/(H-c)=R := by rw [hunit,div_one]
      rw [hz,hdiv]
      exact htube t)
  change x (shiftTime c _) ≤ 2*b at hh
  rwa [hend] at hh

end
end MindFormal.A641Awareness
