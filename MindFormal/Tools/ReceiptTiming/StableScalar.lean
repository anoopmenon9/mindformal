import MindFormal.Tools.ReceiptTiming.IntegralGronwall
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

/-- The global scalar variation-of-constants solution. -/
def scalarSolution (a b : ℝ → ℝ) (v₀ t : ℝ) : ℝ :=
  Real.exp (∫ s in (0:ℝ)..t,a s)*
    (v₀+∫ s in (0:ℝ)..t,Real.exp (-(∫ r in (0:ℝ)..s,a r))*b s)

theorem scalarSolution_zero (a b : ℝ → ℝ) (v₀ : ℝ) :
    scalarSolution a b v₀ 0=v₀ := by simp [scalarSolution]

theorem scalarSolution_deriv (a b : ℝ → ℝ) (ha : Continuous a)
    (hb : Continuous b) (v₀ t : ℝ) :
    HasDerivAt (scalarSolution a b v₀)
      (a t*scalarSolution a b v₀ t+b t) t := by
  let A := fun t : ℝ ↦ ∫ s in (0:ℝ)..t,a s
  have hA (t : ℝ) : HasDerivAt A (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hc : Continuous (fun s ↦ Real.exp (-A s)*b s) :=
    (Real.continuous_exp.comp
      (continuous_iff_continuousAt.mpr (fun t ↦ (hA t).continuousAt)).neg).mul hb
  have hB := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add v₀
  convert (hA t).exp.mul hB using 1
  · rfl
  · dsimp [scalarSolution,A]
    have he : Real.exp (∫ s in (0:ℝ)..t,a s)*
        Real.exp (-(∫ s in (0:ℝ)..t,a s))=1 := by
      rw [← Real.exp_add]; simp
    linear_combination -(b t)*he

/-- A stable scalar equation converges to its limiting stationary value.
The coefficient need only be positive eventually. -/
theorem stable_scalar_limit (v μ F : ℝ → ℝ) (J m : ℝ) (hm : 0<m)
    (hd : ∀ t, HasDerivAt v (-μ t*(v t-J)+F t) t)
    (hμ : ∀ᶠ t in atTop, m≤μ t)
    (hF : Tendsto F atTop (𝓝 0)) : Tendsto v atTop (𝓝 J) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsmall : ∀ᶠ t in atTop, |F t|<m*ε/2 := by
    have hp : 0<m*ε/2 := by positivity
    simpa only [Real.dist_eq,sub_zero] using
      (Metric.tendsto_nhds.mp hF) (m*ε/2) hp
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hμ.and hsmall)
  let z := fun t ↦ (v t-J)^2
  have hz (t : ℝ) : HasDerivAt z
      (2*(v t-J)*(-μ t*(v t-J)+F t)) t := by
    convert ((hd t).sub_const J).pow 2 using 1; ring
  have he : Tendsto (fun t : ℝ ↦ z T*Real.exp (-m*(t-T))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun t : ℝ ↦ t-T) atTop atTop := by
      apply tendsto_atTop.2
      intro r
      exact eventually_atTop.2 ⟨r+T,fun t ht ↦ by linarith⟩
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hshift.const_mul_atTop hm)
    simpa only [Function.comp_apply,neg_mul,mul_zero] using hh.const_mul (z T)
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((tendsto_order.mp he).2 (ε^2/4) (by positivity))
  refine ⟨max T R,fun t ht ↦ ?_⟩
  have hTt : T≤t := (le_max_left T R).trans ht
  have hbound : ∀ s ∈ Ico T t,
      2*(v s-J)*(-μ s*(v s-J)+F s) ≤ -m*z s+m*ε^2/4 := by
    intro s hs
    obtain ⟨hms,hfs⟩ := hT s hs.1
    have hfsq : (F s)^2 ≤ (m*ε/2)^2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg (F s)) (by positivity : 0≤m*ε/2)).2 hfs.le
    have hy : 2*F s*(v s-J) ≤ m*(v s-J)^2+m*ε^2/4 := by
      have hh : m*(2*F s*(v s-J)) ≤
          m*(m*(v s-J)^2+m*ε^2/4) := by
        nlinarith [sq_nonneg (F s-m*(v s-J))]
      exact (mul_le_mul_iff_right₀ hm).mp hh
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr hms) (sq_nonneg (v s-J))]
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (show ContinuousOn z (Icc T t) from
      fun s _ ↦ (hz s).continuousAt.continuousWithinAt)
    (fun s _ r hr ↦ (hz s).hasDerivWithinAt.liminf_right_slope_le hr)
    (le_refl (z T)) hbound t ⟨hTt,le_rfl⟩
  have hform : gronwallBound (z T) (-m) (m*ε^2/4) (t-T) =
      z T*Real.exp (-m*(t-T))+ε^2/4*(1-Real.exp (-m*(t-T))) := by
    rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hm.ne')]
    field_simp
    ring
  rw [hform] at hg
  have hl : z t<ε^2 := by
    have hdec := hR t ((le_max_right T R).trans ht)
    have hpos := Real.exp_pos (-m*(t-T))
    nlinarith [sq_nonneg ε]
  rw [Real.dist_eq]
  have habs : |v t-J|^2<ε^2 := by simpa only [sq_abs] using hl
  nlinarith [abs_nonneg (v t-J)]

end
end MindFormal.ReceiptTiming
