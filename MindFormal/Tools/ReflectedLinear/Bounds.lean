import MindFormal.Tools.ReflectedOU.IntegratingFactor
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ReflectedLinear
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- W0, L85. For a continuous centered innovation bounded by b through t,
its integrating-factor lift has physical size at most 2b. No derivative,
finite variation, independence or probability assumption is imposed on w. -/
theorem filtered_bound {H ν b : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (w : C(HorizonTime H, ℝ)) (t : HorizonTime H)
    (hb : 0 ≤ b) (hw : ∀ s, s ≤ t → |w s| ≤ b) :
    |Real.exp (-ν*t) * ReflectedOU.lift hH ν w t| ≤ 2*b := by
  have hc : Continuous (fun s : ℝ ↦ ν * Real.exp (ν*s) * w.IccExtend hH s) := by fun_prop
  have hk : Continuous (fun s : ℝ ↦ ν * Real.exp (ν*s) * b) := by fun_prop
  have hval : (∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν*s)) =
      Real.exp (ν*t)-1 := by
    have hh := ReflectedOU.decay_integral (-ν) 0 (t : ℝ)
    simp only [neg_neg,mul_zero,Real.exp_zero,neg_mul,intervalIntegral.integral_neg] at hh
    linarith
  have hi : |∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν*s) * w.IccExtend hH s| ≤
      (Real.exp (ν*t)-1)*b := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), |ν * Real.exp (ν*s) * w.IccExtend hH s| :=
        intervalIntegral.abs_integral_le_integral_abs t.property.1
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν*s) * b := by
        apply intervalIntegral.integral_mono_on t.property.1 (hc.abs.intervalIntegrable _ _)
          (hk.intervalIntegrable _ _)
        intro s hs
        let sH : HorizonTime H := ⟨s,hs.1,hs.2.trans t.property.2⟩
        rw [show w.IccExtend hH s = w sH from Set.IccExtend_val hH w sH,
          abs_mul,abs_of_nonneg (mul_nonneg hν (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_left (hw sH hs.2) (mul_nonneg hν (Real.exp_pos _).le)
      _ = _ := by rw [intervalIntegral.integral_mul_const,hval]
  have hexp : Real.exp (-ν*t)*Real.exp (ν*t) = 1 := by
    rw [← Real.exp_add]
    simp [neg_mul]
  change |Real.exp (-ν*t) * (Real.exp (ν*t)*w t - _)| ≤ _
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-ν*t) * (|Real.exp (ν*t)*w t| +
        |∫ s in (0 : ℝ)..(t : ℝ), ν * Real.exp (ν*s) * w.IccExtend hH s|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le
    _ ≤ Real.exp (-ν*t) * (Real.exp (ν*t)*b + (Real.exp (ν*t)-1)*b) := by
      gcongr
      simpa only [abs_mul,abs_of_pos (Real.exp_pos _)] using
        mul_le_mul_of_nonneg_left (hw t le_rfl) (Real.exp_pos (ν*t)).le
    _ = 2*b*(Real.exp (-ν*t)*Real.exp (ν*t))-Real.exp (-ν*t)*b := by ring
    _ = 2*b-Real.exp (-ν*t)*b := by rw [hexp,mul_one]
    _ ≤ 2*b := sub_le_self _ (mul_nonneg (Real.exp_pos _).le hb)

/-- W0, L85. Adding a nonnegative deterministic base to the weighted
innovation has a scaled minimal floor correction at most 2b. The physical
floor may be touched; no positive floor clearance is required. -/
theorem correction_bound {H ν b : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (base w : C(HorizonTime H, ℝ)) (t : HorizonTime H)
    (hb : 0 ≤ b) (hbase : ∀ s, s ≤ t → 0 ≤ base s)
    (hw : ∀ s, s ≤ t → |w s| ≤ b) :
    Real.exp (-ν*t) * floorRegulator (base + ReflectedOU.lift hH ν w) t ≤ 2*b := by
  have hreg : floorRegulator (base + ReflectedOU.lift hH ν w) t ≤
      2*b*Real.exp (ν*t) := by
    apply floorRegulator_le _ t (by positivity)
    intro s hs
    have hf := filtered_bound hH hν w s hb (fun u hu ↦ hw u (hu.trans hs))
    have hinv : Real.exp (-ν*s)*Real.exp (ν*s) = 1 := by
      rw [← Real.exp_add]
      simp [neg_mul]
    have hlift : |ReflectedOU.lift hH ν w s| ≤ 2*b*Real.exp (ν*s) := by
      rw [abs_mul,abs_of_pos (Real.exp_pos _)] at hf
      have hh := mul_le_mul_of_nonneg_right hf (Real.exp_pos (ν*s)).le
      calc
        _ = (Real.exp (-ν*s)*Real.exp (ν*s))*|ReflectedOU.lift hH ν w s| := by rw [hinv,one_mul]
        _ = Real.exp (-ν*s)*|ReflectedOU.lift hH ν w s| * Real.exp (ν*s) := by ring
        _ ≤ _ := hh
    have hle : Real.exp (ν*(s : ℝ)) ≤ Real.exp (ν*(t : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hν)
    change -(base s + ReflectedOU.lift hH ν w s) ≤ _
    have hh := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*b by positivity)
    linarith [hbase s hs,neg_le_abs (ReflectedOU.lift hH ν w s)]
  have hinv : Real.exp (-ν*t)*Real.exp (ν*t) = 1 := by
    rw [← Real.exp_add]
    simp [neg_mul]
  calc
    _ ≤ Real.exp (-ν*t)*(2*b*Real.exp (ν*t)) :=
      mul_le_mul_of_nonneg_left hreg (Real.exp_pos _).le
    _ = 2*b*(Real.exp (-ν*t)*Real.exp (ν*t)) := by ring
    _ = 2*b := by rw [hinv,mul_one]

/-- W0, L85. Primitive-driver perturbation of two complete scalar reflected
linear equations. The same start and target error at most a imply error at
most a+2b; this stronger direct dissipative estimate implies W0's a+4b.
P: nonnegative horizon/rate and continuous physical paths/drivers, with
integrable drifts and minimal regulators in ScalarDynamics. E: the centered
driver bound b, target bound a and equal starts. No native event or chance
is supplied. Both target functions may depend on the complete noisy run. -/
theorem target_comparison {H ν a b : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (x y w : C(HorizonTime H, ℝ)) (f g target reference : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hy : ScalarDynamics hH y 0 g)
    (hf : ∀ s : HorizonTime H, f s = ν*(target s-x s))
    (hg : ∀ s : HorizonTime H, g s = ν*(reference s-y s))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstart : x ⟨0,le_rfl,hH⟩ = y ⟨0,le_rfl,hH⟩)
    (t : HorizonTime H) (htarget : ∀ s, s ≤ t → |target s-reference s| ≤ a)
    (hdriver : ∀ s, s ≤ t → |w s-w ⟨0,le_rfl,hH⟩| ≤ b) :
    |x t-y t| ≤ a+2*b := by
  let ya := y + ContinuousMap.const _ a
  let xa := x + ContinuousMap.const _ a
  have hupper : x t-ya t ≤ 2*b := by
    apply scalar_dissipative_upper_comparison hH x ya w 0 f g hx hy.integrable
      (fun s ↦ add_nonneg (hy.nonnegative s) ha) ?_ t hb ?_ ?_ ?_
    · obtain ⟨k,_,hm,_,he⟩ := hy.regulator
      refine ⟨k,hm,?_⟩
      intro s
      change y s+a = y ⟨0,le_rfl,hH⟩+a + _ + (0-0)+k s
      have hh := he s
      change y s = y ⟨0,le_rfl,hH⟩ + _ + (0-0)+k s at hh
      linarith
    · change x ⟨0,le_rfl,hH⟩-(y ⟨0,le_rfl,hH⟩+a) ≤ b
      rw [hstart]
      linarith
    · intro s hs
      simpa only [ContinuousMap.zero_apply,sub_zero,zero_sub] using hdriver s hs
    · intro s hs hxy
      rw [hf,hg]
      apply mul_le_mul_of_nonneg_left _ hν
      have hh := (abs_le.mp (htarget s hs)).2
      change y s+a ≤ x s at hxy
      linarith
  have hlower : y t-xa t ≤ 2*b := by
    apply scalar_dissipative_upper_comparison hH y xa 0 w g f hy hx.integrable
      (fun s ↦ add_nonneg (hx.nonnegative s) ha) ?_ t hb ?_ ?_ ?_
    · obtain ⟨k,_,hm,_,he⟩ := hx.regulator
      refine ⟨k,hm,?_⟩
      intro s
      change x s+a = x ⟨0,le_rfl,hH⟩+a + _ + (w s-w ⟨0,le_rfl,hH⟩)+k s
      linarith [he s]
    · change y ⟨0,le_rfl,hH⟩-(x ⟨0,le_rfl,hH⟩+a) ≤ b
      rw [hstart]
      linarith
    · intro s hs
      simpa only [ContinuousMap.zero_apply,sub_self,zero_sub,abs_neg] using hdriver s hs
    · intro s hs hyx
      rw [hg,hf]
      apply mul_le_mul_of_nonneg_left _ hν
      have hh := (abs_le.mp (htarget s hs)).1
      change x s+a ≤ y s at hyx
      linarith
  change x t-(y t+a) ≤ 2*b at hupper
  change y t-(x t+a) ≤ 2*b at hlower
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- W0, L85: the source's conservative a+4b error, derived from the
stronger dissipative comparison. A subinterval innovation bounded by 2b
therefore gives a+8b at this deliberately conservative source scale. -/
theorem target_comparison_source {H ν a b : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (x y w : C(HorizonTime H, ℝ)) (f g target reference : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hy : ScalarDynamics hH y 0 g)
    (hf : ∀ s : HorizonTime H, f s = ν*(target s-x s))
    (hg : ∀ s : HorizonTime H, g s = ν*(reference s-y s))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstart : x ⟨0,le_rfl,hH⟩ = y ⟨0,le_rfl,hH⟩)
    (t : HorizonTime H) (htarget : ∀ s, s ≤ t → |target s-reference s| ≤ a)
    (hdriver : ∀ s, s ≤ t → |w s-w ⟨0,le_rfl,hH⟩| ≤ b) :
    |x t-y t| ≤ a+4*b := by
  have hh := target_comparison hH hν x y w f g target reference hx hy hf hg ha hb hstart
    t htarget hdriver
  linarith

/-- W0, L85. A nonnegative upper bound on the target bounds the complete
reflected activity by max(start, target bound)+4b. This follows from the
stronger dissipative bound with 2b and allows contact with the floor. -/
theorem upper_envelope {H ν b U : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (x w : C(HorizonTime H, ℝ)) (f target : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f)
    (hf : ∀ s : HorizonTime H, f s = ν*(target s-x s))
    (hb : 0 ≤ b) (hU : 0 ≤ U) (t : HorizonTime H)
    (htarget : ∀ s, s ≤ t → target s ≤ U)
    (hdriver : ∀ s, s ≤ t → |w s-w ⟨0,le_rfl,hH⟩| ≤ b) :
    x t ≤ max (x ⟨0,le_rfl,hH⟩) U+4*b := by
  let M := max (x ⟨0,le_rfl,hH⟩) U
  let y : C(HorizonTime H, ℝ) := ContinuousMap.const _ M
  have hm : 0 ≤ M := hU.trans (le_max_right _ _)
  have he : x t-y t ≤ 2*b := by
    apply scalar_dissipative_upper_comparison hH x y w 0 f (fun _ ↦ 0) hx
      (by simp) (fun _ ↦ hm) ?_ t hb ?_ ?_ ?_
    · refine ⟨0,fun _ _ _ ↦ le_rfl,?_⟩
      intro s
      simp [y]
    · change x ⟨0,le_rfl,hH⟩-M ≤ b
      have hh := le_max_left (x ⟨0,le_rfl,hH⟩) U
      dsimp only [M]
      linarith
    · intro s hs
      simpa using hdriver s hs
    · intro s hs hxy
      rw [hf]
      apply mul_nonpos_of_nonneg_of_nonpos hν
      have hh : target s ≤ M := (htarget s hs).trans (le_max_right _ _)
      change M ≤ x s at hxy
      linarith
  change x t-M ≤ 2*b at he
  change x t ≤ M+4*b
  linarith

/-- W0, L85. Restricting a primitive bounded by b to an interval and
recentering it costs 2b. The conservative source comparison therefore costs
a+8b. Here w is the restricted primitive before recentering; its start value
need not vanish. No independent increment or stochastic restart is assumed. -/
theorem target_comparison_subinterval {H ν a b : ℝ} (hH : 0 ≤ H) (hν : 0 ≤ ν)
    (x y w : C(HorizonTime H, ℝ)) (f g target reference : ℝ → ℝ)
    (hx : ScalarDynamics hH x w f) (hy : ScalarDynamics hH y 0 g)
    (hf : ∀ s : HorizonTime H, f s = ν*(target s-x s))
    (hg : ∀ s : HorizonTime H, g s = ν*(reference s-y s))
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstart : x ⟨0,le_rfl,hH⟩ = y ⟨0,le_rfl,hH⟩)
    (t : HorizonTime H) (htarget : ∀ s, s ≤ t → |target s-reference s| ≤ a)
    (hprimitive : ∀ s, s ≤ t → |w s| ≤ b) :
    |x t-y t| ≤ a+8*b := by
  have hh := target_comparison_source hH hν x y w f g target reference hx hy hf hg
    ha (show 0 ≤ 2*b by positivity) hstart t htarget (by
      intro s hs
      calc
        |w s-w ⟨0,le_rfl,hH⟩| ≤ |w s|+|w ⟨0,le_rfl,hH⟩| := abs_sub _ _
        _ ≤ b+b := add_le_add (hprimitive s hs)
          (hprimitive _ (by exact t.property.1))
        _ = 2*b := by ring)
  nlinarith

end
end MindFormal.ReflectedLinear
