import MindFormal.Tools.A617Settling.CorrectedMGF
import MindFormal.Tools.GroupsWorld.TimeCut
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open A617Settling
open scoped NNReal ENNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- A bounded predictable original finite-source integral whose actual
integrated squared row norm is deterministic has the centered Gaussian law
with that variance. The integrand may depend on the entire original past.
The law is proved by normalizing every real exponential tilt; it is not a
Gaussianity or independence premise. This terminal lemma is the analytic
step for the constant-norm process construction. -/
theorem deterministic_bracket_hasLaw (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (Q : ℝ≥0) (hQ : rowEnergyPath (finiteRow T f) T =ᵐ[μ] fun _ ↦ (Q : ℝ)) :
    HasLaw (itoVec hB T f : Ω → ℝ) (gaussianReal 0 Q) μ := by
  apply DeterministicBrownianShift.hasLaw_of_gaussian_mgf
    (Lp.aestronglyMeasurable _).aemeasurable 0 Q
  funext c
  have hb j : ∀ᵐ p ∂predMeasure ℱ μ T, |(c • f j) p| ≤ |c| * K := by
    filter_upwards [hf j, Lp.coeFn_smul c (f j)] with p hp he
    rw [he, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg c)
  have hn := boundedLikelihood_normalized hB T (fun j ↦ c • f j)
    (|c| * K) (mul_nonneg (abs_nonneg c) hK) hb
  have he : (fun ω ↦ Real.exp (c * (itoVec hB T f : Ω → ℝ) ω)) =ᵐ[μ]
      fun ω ↦ Real.exp ((Q : ℝ) * c ^ 2 / 2) *
        boundedLikelihood hB T (fun j ↦ c • f j) ω := by
    filter_upwards [Lp.coeFn_smul c (itoVec hB T f), finiteEnergy_smul T c f, hQ]
      with ω hi hsq hq
    rw [boundedLikelihood, itoVec_smul, hi, Pi.smul_apply, smul_eq_mul, hsq, hq,
      ← Real.exp_add]
    congr 1
    ring
  change (∫ ω, Real.exp (c * (itoVec hB T f : Ω → ℝ) ω) ∂μ) = _
  rw [integral_congr_ae he, integral_const_mul, hn.2, mul_one]
  simp only [zero_mul, zero_add]

end
end MindFormal.A699Shared
