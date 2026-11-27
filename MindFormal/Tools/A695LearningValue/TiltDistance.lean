import MindFormal.Tools.A695LearningValue.TiltMoment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Settling GroupsWorld ItoFiltration Filter
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Every measurable event has a uniform change-of-measure bound. The
free positive split parameter makes the bound vanish with original-row
energy and requires no regularity of the event's native timed records. -/
theorem tilt_event_distance (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {K E δ : ℝ} (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (hE : ∀ᵐ ω ∂μ, rowEnergyPath (finiteRow T f) T ω ≤ E)
    (hδ : 0 < δ) {A : Set Ω} (hA : MeasurableSet A) :
    |(boundedTilt hB T f).real A-μ.real A| ≤ δ+(Real.exp E-1)/δ := by
  let L := boundedLikelihood hB T f
  have hL := boundedLikelihood_normalized hB T f K hK hf
  have hs := likelihood_square_error hB T f hK hf hE
  have hQ := boundedTilt_isProbabilityMeasure hB T f K hK hf
  let : IsProbabilityMeasure (boundedTilt hB T f) := hQ
  have hi : Integrable (fun ω ↦ L ω-1) μ := hL.1.sub (integrable_const 1)
  have hsq : Integrable (fun ω ↦ (L ω-1)^2) μ := by
    apply ((hs.1.sub (hL.1.const_mul 2)).add (integrable_const (1 : ℝ))).congr
    exact Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply,Pi.add_apply,L]
      ring
  have hprob : (boundedTilt hB T f).real A = ∫ ω in A, L ω ∂μ := by
    calc
      _ = ∫ _ω in A, (1 : ℝ) ∂boundedTilt hB T f := by simp
      _ = ∫ ω in A, L ω ∂μ := by
        rw [boundedTilt,setIntegral_withDensity_eq_setIntegral_toReal_smul
          ((boundedLikelihood_measurable hB T f).ennreal_ofReal)
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ hA]
        simp only [smul_eq_mul,mul_one]
        apply integral_congr_ae
        exact Eventually.of_forall fun ω ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hident : (boundedTilt hB T f).real A-μ.real A = ∫ ω in A, (L ω-1) ∂μ := by
    rw [integral_sub hL.1.integrableOn (integrable_const 1),integral_const,hprob]
    simp only [L,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  have hb (ω : Ω) : |L ω-1| ≤ δ+(L ω-1)^2/δ := by
    have hh := sq_nonneg (|L ω-1|-δ)
    have hsquare : |L ω-1|^2=(L ω-1)^2 := sq_abs _
    have he : ((L ω-1)^2/δ)*δ=(L ω-1)^2 := div_mul_cancel₀ _ hδ.ne'
    nlinarith [abs_nonneg (L ω-1)]
  have hglobal : (∫ ω, |L ω-1| ∂μ) ≤ δ+(Real.exp E-1)/δ := by
    calc
      _ ≤ ∫ ω, δ+(L ω-1)^2/δ ∂μ :=
        integral_mono hi.abs ((integrable_const δ).add (hsq.div_const δ)) hb
      _ = δ+(∫ ω, (L ω-1)^2 ∂μ)/δ := by
        rw [integral_add (integrable_const δ) (hsq.div_const δ),integral_div]
        simp
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hs.2 hδ.le)
  rw [hident]
  calc
    _ ≤ ∫ ω in A, |L ω-1| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, |L ω-1| ∂μ :=
      integral_mono_measure μ.restrict_le_self (Eventually.of_forall fun ω ↦ abs_nonneg _) hi.abs
    _ ≤ _ := hglobal

end
end MindFormal.A695LearningValue
