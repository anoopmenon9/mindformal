import MindFormal.Tools.A695GamesRoles.Prediction
import MindFormal.Tools.A630GameLearning.Sampling

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]

def freeProbability (K : Kernel X R) (free reply : Set R) (x : X) : ℝ :=
  (cond (K x) free).real reply

theorem freeProbability_measurable (K : Kernel X R) [IsMarkovKernel K]
    {free reply : Set R} (hf : MeasurableSet free) (hr : MeasurableSet reply) :
    Measurable (freeProbability K free reply) := by
  have he : freeProbability K free reply = fun x ↦
      (K x).real (free ∩ reply)/(K x).real free := by
    funext x
    exact A640Standards.KernelError.conditional_real _ _ _ hf
  rw [he]
  exact ((K.measurable_coe (hf.inter hr)).ennreal_toReal).div
    ((K.measurable_coe hf).ennreal_toReal)

theorem freeProbability_bounds (K : Kernel X R) [IsMarkovKernel K]
    (free reply : Set R) (x : X) : freeProbability K free reply x ∈ Icc (0:ℝ) 1 := by
  by_cases hz : (K x) free = 0
  · simp [freeProbability, ProbabilityTheory.cond, hz]
  · let := cond_isProbabilityMeasure hz
    exact ⟨measureReal_nonneg, measureReal_le_one⟩

private theorem error_integrable (π : Measure X) [IsProbabilityMeasure π]
    {h p : X → ℝ} (hh : Measurable h) (hp : Measurable p)
    (hbound : ∀ x, h x ∈ Icc (0:ℝ) 1) (pbound : ∀ x, p x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x ↦ (h x-p x)^2) π := by
  apply MinorizedInvariant.bounded_integrable π ((hh.sub hp).pow_const 2)
    (C := 1)
  intro x
  change ‖(h x-p x)^2‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle : |h x-p x| ≤ 1 := by rw [abs_le]; constructor <;>
    linarith [(hbound x).1,(hbound x).2,(pbound x).1,(pbound x).2]
  nlinarith [sq_abs (h x-p x), abs_nonneg (h x-p x)]

theorem common_probe_integrated (K : Kernel X R) [IsMarkovKernel K]
    (π : Measure X) [IsProbabilityMeasure π] {free reply : Set R}
    (hf : MeasurableSet free) (hr : MeasurableSet reply)
    (hfree : ∀ᵐ x ∂π, (K x) free ≠ 0)
    {hL hC : X → ℝ} (hmL : Measurable hL) (hmC : Measurable hC)
    (hbL : ∀ x, hL x ∈ Icc (0:ℝ) 1) (hbC : ∀ x, hC x ∈ Icc (0:ℝ) 1) :
    (∫ x, (∫ r, squaredLoss reply (hL x) r ∂cond (K x) free) ∂π) -
      (∫ x, (∫ r, squaredLoss reply (hC x) r ∂cond (K x) free) ∂π) =
      ∫ x, ((hL x-freeProbability K free reply x)^2 -
        (hC x-freeProbability K free reply x)^2) ∂π := by
  let p := freeProbability K free reply
  have hp : Measurable p := freeProbability_measurable K hf hr
  have hb : ∀ x, p x ∈ Icc (0:ℝ) 1 := freeProbability_bounds K free reply
  have hiL := error_integrable π hmL hp hbL hb
  have hiC := error_integrable π hmC hp hbC hb
  have hv : Integrable (fun x ↦ p x*(1-p x)) π := by
    apply MinorizedInvariant.bounded_integrable π (hp.mul (measurable_const.sub hp))
      (C := 1)
    intro x
    change ‖p x*(1-p x)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hb x).1 (by linarith [(hb x).2]))]
    nlinarith [(hb x).1,(hb x).2,sq_nonneg (p x)]
  have hL : (fun x ↦ ∫ r, squaredLoss reply (hL x) r ∂cond (K x) free) =ᵐ[π]
      fun x ↦ p x*(1-p x)+(hL x-p x)^2 := by
    filter_upwards [hfree] with x hx
    let := cond_isProbabilityMeasure hx
    exact squaredLoss_integral _ hr _
  have hC : (fun x ↦ ∫ r, squaredLoss reply (hC x) r ∂cond (K x) free) =ᵐ[π]
      fun x ↦ p x*(1-p x)+(hC x-p x)^2 := by
    filter_upwards [hfree] with x hx
    let := cond_isProbabilityMeasure hx
    exact squaredLoss_integral _ hr _
  rw [integral_congr_ae hL, integral_congr_ae hC,
    integral_add hv hiL, integral_add hv hiC, integral_sub hiL hiC]
  ring

end
end MindFormal.A695GamesRoles
