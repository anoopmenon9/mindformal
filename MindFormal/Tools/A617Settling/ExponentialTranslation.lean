import MindFormal.Tools.A617Settling.ExponentialObservation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
set_option linter.style.header false

/-! The scalar exponential observation has its exact translated tail integral. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory

theorem integral_unitExp (g : ℝ → ℝ) :
    ∫ s, g s ∂expMeasure 1 = ∫ s in Ioi (0 : ℝ), Real.exp (-s)*g s := by
  change (∫ s, g s ∂volume.withDensity (exponentialPDF 1)) = _
  have hpdf : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hpdf
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  change (∫ s, (exponentialPDF 1 s).toReal*g s) = _
  have he : (fun s ↦ (exponentialPDF 1 s).toReal*g s) =
      (Ici (0 : ℝ)).indicator (fun s ↦ Real.exp (-s)*g s) := by
    funext s
    by_cases hs : 0 ≤ s
    · rw [exponentialPDF_of_nonneg hs]
      simp [hs, Real.exp_nonneg]
    · rw [exponentialPDF_of_neg (lt_of_not_ge hs)]
      simp [hs]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

theorem integral_unitExp_translate (h : ℝ → ℝ) (t : ℝ) :
    ∫ s, h (t+s) ∂expMeasure 1 =
      Real.exp t * ∫ u in Ioi t, Real.exp (-u)*h u := by
  rw [integral_unitExp]
  have hp : (fun s : ℝ ↦ t+s) ⁻¹' Ioi t = Ioi (0 : ℝ) := by
    ext s
    simp
  have ht := (measurePreserving_add_left (volume : Measure ℝ) t).setIntegral_preimage_emb
    (Homeomorph.addLeft t).measurableEmbedding (fun u ↦ Real.exp (-u)*h u) (Ioi t)
  rw [hp] at ht
  rw [← ht, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  change Real.exp (-s)*h (t+s) = Real.exp t * (Real.exp (-(t+s))*h (t+s))
  rw [← mul_assoc, ← Real.exp_add]
  congr 1
  congr 1
  ring

end
end MindFormal.A617Settling
