import MindFormal.Tools.A699Shared.DeterministicBracket
import Mathlib.Probability.ConditionalProbability
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld A617Settling
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- An original predictable integral supported on a history event, with
deterministic energy on that event, has the Gaussian conditional
distribution there. The proof normalizes the actual bounded exponential
for every real tilt. The event-gated row and its energy are supplied by
predictable restriction, not by a conditional-Gaussian premise. -/
theorem event_bracket_hasLaw (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (g : J → Lp ℝ 2 (predMeasure ℱ μ T)) (K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |g j p| ≤ K)
    {A : Set Ω} (hA : MeasurableSet A) (hpos : μ A ≠ 0)
    (X : Ω → ℝ) (hX : AEMeasurable X μ) (Q : ℝ≥0)
    (hI : (itoVec hB T g : Ω → ℝ) =ᵐ[μ] A.indicator X)
    (hQ : rowEnergyPath (finiteRow T g) T =ᵐ[μ] A.indicator (fun _ ↦ (Q : ℝ))) :
    HasLaw X (gaussianReal 0 Q) μ[|A] := by
  classical
  let := cond_isProbabilityMeasure hpos
  apply DeterministicBrownianShift.hasLaw_of_gaussian_mgf
    (hX.mono_ac cond_absolutelyContinuous) 0 Q
  funext c
  have hb j : ∀ᵐ p ∂predMeasure ℱ μ T, |(c • g j) p| ≤ |c| * K := by
    filter_upwards [hg j, Lp.coeFn_smul c (g j)] with p hp he
    rw [he, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg c)
  have hn := boundedLikelihood_normalized hB T (fun j ↦ c • g j)
    (|c| * K) (mul_nonneg (abs_nonneg c) hK) hb
  let L := boundedLikelihood hB T (fun j ↦ c • g j)
  have he : ∀ᵐ ω ∂μ, L ω =
      if ω ∈ A then Real.exp (c * X ω - (Q : ℝ) * c ^ 2 / 2) else 1 := by
    filter_upwards [Lp.coeFn_smul c (itoVec hB T g),
      finiteEnergy_smul T c g, hI, hQ] with ω hi hsq hx hq
    dsimp only [L, boundedLikelihood]
    rw [itoVec_smul, hi, Pi.smul_apply, smul_eq_mul, hsq, hx, hq]
    by_cases ha : ω ∈ A
    · rw [indicator_of_mem ha, indicator_of_mem ha, ite_eq_left ha]
      congr 1
      ring
    · simp only [indicator_of_notMem ha, mul_zero, zero_div, sub_zero,
        Real.exp_zero, ite_eq_right ha]
  have hAc : (∫ ω in Aᶜ, L ω ∂μ) = μ.real Aᶜ := by
    calc
      _ = ∫ _ in Aᶜ, (1 : ℝ) ∂μ := integral_congr_ae (by
        filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hA.compl] with ω hω ha
        rw [hω, ite_eq_right ha])
      _ = _ := by simp
  have hLA : (∫ ω in A, L ω ∂μ) = μ.real A := by
    have hs := integral_add_compl hA hn.1
    rw [hAc, hn.2, measureReal_compl hA] at hs
    have hu : μ.real univ = 1 := by simp
    rw [hu] at hs
    linarith
  have hmgf : (∫ ω in A, Real.exp (c * X ω) ∂μ) =
      Real.exp ((Q : ℝ) * c ^ 2 / 2) * μ.real A := by
    calc
      _ = ∫ ω in A, Real.exp ((Q : ℝ) * c ^ 2 / 2) * L ω ∂μ :=
        integral_congr_ae (by
          filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hA] with ω hω ha
          rw [hω, ite_eq_left ha, ← Real.exp_add]
          congr 1
          ring)
      _ = _ := by rw [integral_const_mul, hLA]
  change (∫ ω, Real.exp (c * X ω) ∂μ[|A]) = _
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    hmgf, ENNReal.toReal_inv]
  have hreal : μ.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpos, measure_ne_top _ _⟩
  simp only [zero_mul, zero_add]
  change (μ.real A)⁻¹ * (Real.exp ((Q : ℝ) * c ^ 2 / 2) * μ.real A) = _
  field_simp [hreal]

end
end MindFormal.A699Shared
