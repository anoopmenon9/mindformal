import MindFormal.Tools.Corridor

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The Taylor remainder step in paragraph 7's first-order expansion.
This is a mathematical estimate on integral equations, not an assumption
that the original noisy native path already satisfies an asymptotic law. -/
namespace MindFormal.ResponsivePerturbation
noncomputable section
open Set MeasureTheory
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting the nonlinear and linearized equations and applying Gronwall
turns a uniform Taylor defect into a full path remainder bound. -/
theorem linearization_remainder_bound (x y z w f g : ℝ → E)
    (A : ℝ → E →L[ℝ] E) (start : E) (χ H K ε : ℝ)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hxC : Continuous x) (hyC : Continuous y) (hzC : Continuous z)
    (hfC : Continuous f) (hgC : Continuous g) (hAC : Continuous A)
    (hx : ∀ t ∈ Icc (0:ℝ) H,
      x t = start+(∫ s in (0:ℝ)..t, f s)+χ • w t)
    (hy : ∀ t ∈ Icc (0:ℝ) H, y t = start+∫ s in (0:ℝ)..t, g s)
    (hz : ∀ t ∈ Icc (0:ℝ) H, z t = (∫ s in (0:ℝ)..t, A s (z s))+w t)
    (hA : ∀ t ∈ Icc (0:ℝ) H, ‖A t‖ ≤ K)
    (hTaylor : ∀ t ∈ Icc (0:ℝ) H, ‖f t-g t-A t (x t-y t)‖ ≤ ε) :
    ∀ t ∈ Icc (0:ℝ) H, ‖x t-y t-χ • z t‖ ≤ ε*H*Real.exp (K*t) := by
  let r := fun t ↦ x t-y t-χ • z t
  have hrC : Continuous r := (hxC.sub hyC).sub (continuous_const.smul hzC)
  have hAz : Continuous (fun t ↦ A t (z t)) := hAC.clm_apply hzC
  have hforcing : Continuous (fun t ↦ f t-g t-χ • A t (z t)) :=
    (hfC.sub hgC).sub (continuous_const.smul hAz)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
      r t = ∫ s in (0:ℝ)..t, f s-g s-χ • A s (z s) := by
    have hfg : IntervalIntegrable (fun s ↦ f s-g s) volume 0 t :=
      (hfC.sub hgC).intervalIntegrable _ _
    have hχAz : IntervalIntegrable (fun s ↦ χ • A s (z s)) volume 0 t :=
      (hAz.const_smul χ).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hfg hχAz,
      intervalIntegral.integral_sub (hfC.intervalIntegrable 0 t) (hgC.intervalIntegrable 0 t),
      intervalIntegral.integral_smul]
    dsimp only [r]
    rw [hx t ht,hy t ht,hz t ht,smul_add]
    abel
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
      ‖f t-g t-χ • A t (z t)‖ ≤ K*‖r t‖+ε := by
    have heq : f t-g t-χ • A t (z t) = A t (r t)+(f t-g t-A t (x t-y t)) := by
      simp only [r,map_sub,map_smul]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add
      (((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _)))
        (hTaylor t ht))
  apply pathwise_integral_gronwall (mul_nonneg hε hH) hK (fun t ↦ ‖r t‖) hrC.norm
    (fun _ _ ↦ norm_nonneg _)
  intro t ht
  rw [he t ht]
  have hb' : ‖∫ s in (0:ℝ)..t, f s-g s-χ • A s (z s)‖ ≤
      ∫ s in (0:ℝ)..t, K*‖r s‖+ε :=
    (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    (intervalIntegral.integral_mono_on ht.1 (hforcing.norm.intervalIntegrable _ _)
      ((continuous_const.mul hrC.norm |>.add continuous_const).intervalIntegrable _ _)
      (fun s hs ↦ hb s ⟨hs.1,hs.2.trans ht.2⟩))
  have hKr : IntervalIntegrable (fun s ↦ K*‖r s‖) volume 0 t :=
    (hrC.norm.const_mul K).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hKr (intervalIntegrable_const (c := ε)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hb'
  simp only [sub_zero,smul_eq_mul] at hb'
  have hh := mul_le_mul_of_nonneg_left ht.2 hε
  linarith

end
end MindFormal.ResponsivePerturbation
