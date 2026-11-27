import MindFormal.Tools.DampedVector
set_option linter.style.header false

/-! Two orthogonal loss modes: the complete rank-one held writer's
propagator and the three-budget by-parts bound. No chapter is imported. -/
namespace MindFormal.DeterministicBrownianShift
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def twoMode (S : Submodule ℝ E) [S.HasOrthogonalProjection] (p q : ℝ) (z : E) : E :=
  p • S.starProjection z + q • Sᗮ.starProjection z

theorem twoMode_contraction (S : Submodule ℝ E) [S.HasOrthogonalProjection] {p q : ℝ}
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (z : E) :
    ‖twoMode S p q z‖ ≤ ‖z‖ := by
  have ho : inner ℝ (S.starProjection z) (Sᗮ.starProjection z) = 0 := by
    rw [S.starProjection_orthogonal_val, real_inner_comm]
    exact S.starProjection_inner_eq_zero z _ (S.orthogonalProjectionOnto z).property
  have hos : inner ℝ (p • S.starProjection z) (q • Sᗮ.starProjection z) = 0 := by
    rw [inner_smul_left, inner_smul_right, ho]
    simp
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_real hos
  have hz := norm_add_sq_eq_norm_sq_add_norm_sq_real ho
  have he : S.starProjection z + Sᗮ.starProjection z = z := by
    rw [S.starProjection_orthogonal_val]
    abel
  rw [he] at hz
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hp, abs_of_nonneg hq] at hs
  have hp₂ : p ^ 2 ≤ 1 := pow_le_one₀ hp hp₁
  have hq₂ : q ^ 2 ≤ 1 := pow_le_one₀ hq hq₁
  have hP := mul_le_mul_of_nonneg_right hp₂ (sq_nonneg ‖S.starProjection z‖)
  have hQ := mul_le_mul_of_nonneg_right hq₂ (sq_nonneg ‖Sᗮ.starProjection z‖)
  change ‖p • S.starProjection z + q • Sᗮ.starProjection z‖ ≤ ‖z‖
  nlinarith [norm_nonneg (p • S.starProjection z + q • Sᗮ.starProjection z),
    norm_nonneg z]

/-- The nonnegative loss-kernel integral has mass at most one.
This charges the entire continuous cumulative innovation. -/
theorem loss_integral_bound {μ : ℝ → ℝ} {ξ : ℝ → E} {H b : ℝ} (hH : 0 ≤ H)
    (hμ : IntervalIntegrable μ volume 0 H) (hμ₀ : ∀ t ∈ Icc 0 H, 0 ≤ μ t)
    (hξ : ContinuousOn ξ (Icc 0 H)) (hb : ∀ t ∈ Icc 0 H, ‖ξ t‖ ≤ b) :
    ‖∫ t in (0 : ℝ)..H, (doseKernel μ H t * μ t) • ξ t‖ ≤
      (1 - doseRetention μ H) * b := by
  have hI := (doseKernel_loss_integrable hμ).smul_continuousOn
    (by simpa only [uIcc_of_le hH] using hξ)
  calc
    _ ≤ ∫ t in (0 : ℝ)..H, ‖(doseKernel μ H t * μ t) • ξ t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hH
    _ ≤ ∫ t in (0 : ℝ)..H, (doseKernel μ H t * μ t) * b := by
      apply intervalIntegral.integral_mono_on hH hI.norm
        ((doseKernel_loss_integrable hμ).mul_const b)
      intro t ht
      have hn := mul_nonneg (doseKernel_pos μ H t).le (hμ₀ t ht)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hb t ht) hn
    _ = _ := by rw [intervalIntegral.integral_mul_const, doseKernel_loss_mass hμ]

/-- CT1 C4's three cumulative-noise budgets. The raw terminal noise
is charged once; each orthogonal loss mode contributes at most one more.
The two rates may vanish independently and may vary in time. -/
theorem two_mode_noise_bound (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    {μ ν : ℝ → ℝ} {ξ : ℝ → E} {H b : ℝ} (hH : 0 ≤ H)
    (hμ : IntervalIntegrable μ volume 0 H) (hν : IntervalIntegrable ν volume 0 H)
    (hμ₀ : ∀ t ∈ Icc 0 H, 0 ≤ μ t) (hν₀ : ∀ t ∈ Icc 0 H, 0 ≤ ν t)
    (hξ : ContinuousOn ξ (Icc 0 H)) (hb : ∀ t ∈ Icc 0 H, ‖ξ t‖ ≤ b) :
    ‖ξ H - ∫ t in (0 : ℝ)..H,
      (doseKernel μ H t * μ t) • S.starProjection (ξ t) +
        (doseKernel ν H t * ν t) • Sᗮ.starProjection (ξ t)‖ ≤ 3 * b := by
  have hP : ContinuousOn (fun t ↦ S.starProjection (ξ t)) (Icc 0 H) :=
    S.starProjection.continuous.comp_continuousOn hξ
  have hQ : ContinuousOn (fun t ↦ Sᗮ.starProjection (ξ t)) (Icc 0 H) :=
    Sᗮ.starProjection.continuous.comp_continuousOn hξ
  have hbP : ∀ t ∈ Icc 0 H, ‖S.starProjection (ξ t)‖ ≤ b :=
    fun t ht ↦ (S.norm_starProjection_apply_le _).trans (hb t ht)
  have hbQ : ∀ t ∈ Icc 0 H, ‖Sᗮ.starProjection (ξ t)‖ ≤ b :=
    fun t ht ↦ (Sᗮ.norm_starProjection_apply_le _).trans (hb t ht)
  have hIP : IntervalIntegrable (fun t ↦
      (doseKernel μ H t * μ t) • S.starProjection (ξ t)) volume 0 H :=
    (doseKernel_loss_integrable hμ).smul_continuousOn
      (by simpa only [uIcc_of_le hH] using hP)
  have hIQ : IntervalIntegrable (fun t ↦
      (doseKernel ν H t * ν t) • Sᗮ.starProjection (ξ t)) volume 0 H :=
    (doseKernel_loss_integrable hν).smul_continuousOn
      (by simpa only [uIcc_of_le hH] using hQ)
  rw [intervalIntegral.integral_add hIP hIQ]
  have hnp := loss_integral_bound hH hμ hμ₀ hP hbP
  have hnq := loss_integral_bound hH hν hν₀ hQ hbQ
  let IP := ∫ t in (0 : ℝ)..H, (doseKernel μ H t * μ t) • S.starProjection (ξ t)
  let IQ := ∫ t in (0 : ℝ)..H, (doseKernel ν H t * ν t) • Sᗮ.starProjection (ξ t)
  have hn : ‖ξ H - (IP + IQ)‖ ≤ ‖ξ H‖ + (‖IP‖ + ‖IQ‖) :=
    (norm_sub_le (ξ H) _).trans
    (add_le_add le_rfl (norm_add_le _ _))
  change ‖ξ H - (IP + IQ)‖ ≤ _
  change ‖IP‖ ≤ _ at hnp
  change ‖IQ‖ ≤ _ at hnq
  have hb₀ : 0 ≤ b := (norm_nonneg (ξ 0)).trans (hb 0 ⟨le_rfl, hH⟩)
  have hrμ : 0 ≤ doseRetention μ H := (Real.exp_pos _).le
  have hrν : 0 ≤ doseRetention ν H := (Real.exp_pos _).le
  nlinarith [hb H ⟨hH, le_rfl⟩, mul_nonneg hrμ hb₀, mul_nonneg hrν hb₀]

end
end MindFormal.DeterministicBrownianShift
