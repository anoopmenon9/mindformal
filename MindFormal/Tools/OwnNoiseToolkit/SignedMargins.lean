import MindFormal.Tools.OwnNoiseToolkit.SignedDose
set_option linter.style.header false

/-! Finite acquisition and retention estimates for signed scalar loss.
The native callers derive the balance and all coefficient bounds. -/
namespace MindFormal.OwnNoiseToolkit
noncomputable section
open Set MeasureTheory

def acquiredLower (φ M t b : ℝ) : ℝ :=
  φ / M * (1 - Real.exp (-M * t)) - b * (1 + M * t * Real.exp (M * t))

def acquiredUpper (φ M t b : ℝ) : ℝ :=
  φ / M * (Real.exp (M * t) - 1) + b * (1 + M * t * Real.exp (M * t))

def retainedLower (V G L J b : ℝ) : ℝ :=
  Real.exp (-G) * V - Real.exp G * L - b * (1 + J * Real.exp J)

theorem integral_exp_affine (c d t : ℝ) (hc : c ≠ 0) :
    (∫ s in (0 : ℝ)..t, Real.exp (c * s+d)) =
      (Real.exp (c * t+d) - Real.exp d) / c := by
  rw [intervalIntegral.integral_comp_mul_add Real.exp hc d, integral_exp]
  simp only [mul_zero, zero_add, smul_eq_mul, div_eq_mul_inv]
  ring

theorem integral_decay (M φ t : ℝ) (hM : 0 < M) :
    (∫ s in (0 : ℝ)..t, Real.exp (-M * (t-s)) * φ) =
      φ/M * (1-Real.exp (-M * t)) := by
  have he : (fun s : ℝ ↦ Real.exp (-M * (t-s)) * φ) =
      fun s ↦ φ * Real.exp (M * s+(-M * t)) := by
    funext s
    rw [show -M * (t-s) = M * s+(-M * t) by ring, mul_comm]
  rw [he, intervalIntegral.integral_const_mul, integral_exp_affine M (-M * t) t hM.ne']
  rw [show M * t + -M * t = 0 by ring, Real.exp_zero]
  ring

theorem integral_growth (M φ t : ℝ) (hM : 0 < M) :
    (∫ s in (0 : ℝ)..t, Real.exp (M * (t-s)) * φ) =
      φ/M * (Real.exp (M * t)-1) := by
  have he : (fun s : ℝ ↦ Real.exp (M * (t-s)) * φ) =
      fun s ↦ φ * Real.exp ((-M) * s+M * t) := by
    funext s
    rw [show M * (t-s) = (-M) * s+M * t by ring, mul_comm]
  rw [he, intervalIntegral.integral_const_mul,
    integral_exp_affine (-M) (M * t) t (neg_ne_zero.mpr hM.ne')]
  rw [show -M * t + M * t = 0 by ring, Real.exp_zero]
  ring

theorem absolute_loss_le_time {μ : ℝ → ℝ} {t M : ℝ} (ht : 0 ≤ t)
    (hμ : IntervalIntegrable μ volume 0 t)
    (hM : ∀ s ∈ Icc 0 t, |μ s| ≤ M) :
    (∫ s in (0 : ℝ)..t, |μ s|) ≤ M * t := by
  calc
    _ ≤ ∫ _s in (0 : ℝ)..t, M :=
      intervalIntegral.integral_mono_on ht hμ.abs intervalIntegrable_const hM
    _ = _ := by simp [mul_comm]

/-- The source's lower acquisition estimate needs no upper forcing bound. -/
theorem acquisition_lower {μ F ξ : ℝ → ℝ} {t M lo b v : ℝ}
    (ht : 0 ≤ t) (hM : 0 < M) (hlo : 0 ≤ lo)
    (hμ : IntervalIntegrable μ volume 0 t) (hF : IntervalIntegrable F volume 0 t)
    (hξ : Continuous ξ) (hcap : ∀ s ∈ Icc 0 t, |μ s| ≤ M)
    (hforcing : ∀ s ∈ Icc 0 t, lo ≤ F s)
    (hb : ∀ s ∈ Icc 0 t, |ξ s| ≤ b)
    (hv : v = (∫ s in (0 : ℝ)..t, doseKernel μ t s * F s) +
      (ξ t - ∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s * ξ s)) :
    acquiredLower lo M t b ≤ v := by
  have hlow : lo / M * (1-Real.exp (-M * t)) ≤
      ∫ s in (0 : ℝ)..t, doseKernel μ t s * F s := by
    rw [← integral_decay M lo t hM]
    have hc : Continuous (fun s : ℝ ↦ Real.exp (-M * (t-s)) * lo) := by fun_prop
    apply intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t)
      (hF.continuousOn_mul (doseKernel_continuousOn hμ))
    intro s hs
    exact mul_le_mul (doseKernel_bounds hμ hs hcap).1 (hforcing s hs)
      hlo (doseKernel_pos μ t s).le
  have hn := abs_le.mp (signed_noise_bound ht hμ hξ hb (absolute_loss_le_time ht hμ hcap))
  unfold acquiredLower
  linarith

/-- Both acquisition bounds, including the growing-kernel upper bound.
No sign condition is imposed on the loss. -/
theorem acquisition_bounds {μ F ξ : ℝ → ℝ} {t M lo hi b v : ℝ}
    (ht : 0 ≤ t) (hM : 0 < M) (hlo : 0 ≤ lo)
    (hμ : IntervalIntegrable μ volume 0 t) (hF : IntervalIntegrable F volume 0 t)
    (hξ : Continuous ξ) (hcap : ∀ s ∈ Icc 0 t, |μ s| ≤ M)
    (hforcing : ∀ s ∈ Icc 0 t, lo ≤ F s ∧ F s ≤ hi)
    (hb : ∀ s ∈ Icc 0 t, |ξ s| ≤ b)
    (hv : v = (∫ s in (0 : ℝ)..t, doseKernel μ t s * F s) +
      (ξ t - ∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s * ξ s)) :
    acquiredLower lo M t b ≤ v ∧ v ≤ acquiredUpper hi M t b := by
  have hiF := hF.continuousOn_mul (doseKernel_continuousOn hμ)
  have hlow : lo/M * (1-Real.exp (-M * t)) ≤
      ∫ s in (0 : ℝ)..t, doseKernel μ t s * F s := by
    rw [← integral_decay M lo t hM]
    have hc : Continuous (fun s : ℝ ↦ Real.exp (-M * (t-s)) * lo) := by fun_prop
    apply intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t) hiF
    intro s hs
    exact mul_le_mul (doseKernel_bounds hμ hs hcap).1 (hforcing s hs).1
      hlo (doseKernel_pos μ t s).le
  have hupp : (∫ s in (0 : ℝ)..t, doseKernel μ t s * F s) ≤
      hi/M * (Real.exp (M * t)-1) := by
    rw [← integral_growth M hi t hM]
    apply intervalIntegral.integral_mono_on ht hiF
      ((by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (M * (t-s)) * hi)).intervalIntegrable 0 t)
    intro s hs
    exact mul_le_mul (doseKernel_bounds hμ hs hcap).2 (hforcing s hs).2
      (hlo.trans (hforcing s hs).1) (Real.exp_pos _).le
  have hn := abs_le.mp (signed_noise_bound ht hμ hξ hb (absolute_loss_le_time ht hμ hcap))
  constructor
  · unfold acquiredLower
    linarith
  · unfold acquiredUpper
    linarith

/-- A finite-retention lower bound retains the realized endpoint and
the absolute forcing bill, and prices signed loss variation separately. -/
theorem retention_lower {μ F ξ : ℝ → ℝ} {t V G L J b v w₀ : ℝ}
    (ht : 0 ≤ t) (hV : 0 ≤ V) (hw₀ : V ≤ w₀)
    (hμ : IntervalIntegrable μ volume 0 t) (hF : IntervalIntegrable F volume 0 t)
    (hξ : Continuous ξ) (hG : (∫ s in (0 : ℝ)..t, μ s) ≤ G)
    (hkernel : ∀ s ∈ Icc 0 t, doseKernel μ t s ≤ Real.exp G)
    (hL : (∫ s in (0 : ℝ)..t, |F s|) ≤ L)
    (hJ : (∫ s in (0 : ℝ)..t, |μ s|) ≤ J)
    (hb : ∀ s ∈ Icc 0 t, |ξ s| ≤ b)
    (hv : v = doseRetention μ t * w₀ +
      (∫ s in (0 : ℝ)..t, doseKernel μ t s * F s) +
      (ξ t - ∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s * ξ s)) :
    retainedLower V G L J b ≤ v := by
  have hinit : Real.exp (-G) * V ≤ doseRetention μ t * w₀ :=
    mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hG)) hw₀ hV (Real.exp_pos _).le
  have hforce : |∫ s in (0 : ℝ)..t, doseKernel μ t s * F s| ≤ Real.exp G * L := by
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, |doseKernel μ t s * F s| :=
        intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in (0 : ℝ)..t, Real.exp G * |F s| := by
        apply intervalIntegral.integral_mono_on ht
          (hF.continuousOn_mul (doseKernel_continuousOn hμ)).abs
          (hF.abs.const_mul _)
        intro s hs
        rw [abs_mul, abs_of_pos (doseKernel_pos μ t s)]
        exact mul_le_mul_of_nonneg_right (hkernel s hs) (abs_nonneg _)
      _ = Real.exp G * (∫ s in (0 : ℝ)..t, |F s|) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (Real.exp_pos G).le
  have hn := abs_le.mp (signed_noise_bound ht hμ hξ hb hJ)
  have hf := (abs_le.mp hforce).1
  unfold retainedLower
  linarith

end
end MindFormal.OwnNoiseToolkit
