import MindFormal.Tools.A617Settling.LikelihoodAlgebra

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Settling GroupsWorld ItoFiltration Filter
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- The second moment of a bounded progressive likelihood is paid by its
actual original-row energy. A small deterministic energy bound therefore
controls the squared change of density, without changing the source space. -/
theorem likelihood_square_error (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {K E : ℝ} (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (hE : ∀ᵐ ω ∂μ, rowEnergyPath (finiteRow T f) T ω ≤ E) :
    Integrable (fun ω ↦ (boundedLikelihood hB T f ω)^2) μ ∧
      (∫ ω, (boundedLikelihood hB T f ω-1)^2 ∂μ) ≤ Real.exp E-1 := by
  let g : J → Lp ℝ 2 (predMeasure ℱ μ T) := fun j ↦ f j+f j
  have hg j : ∀ᵐ p ∂predMeasure ℱ μ T, |g j p| ≤ 2*K := by
    filter_upwards [hf j,Lp.coeFn_add (f j) (f j)] with p hp he
    change |(f j+f j) p| ≤ 2*K
    rw [he]
    exact (abs_add_le _ _).trans (by linarith)
  have hL := boundedLikelihood_normalized hB T f K hK hf
  have hG := boundedLikelihood_normalized hB T g (2*K) (by positivity) hg
  have heq : (fun ω ↦ (boundedLikelihood hB T f ω)^2) =ᵐ[μ]
      fun ω ↦ boundedLikelihood hB T g ω *
        Real.exp (rowEnergyPath (finiteRow T f) T ω) := by
    filter_upwards [boundedLikelihood_shift hB T f f] with ω hs
    change _ = boundedLikelihood hB T (fun j ↦ f j+f j) ω * _
    rw [hs,rowCovPath_self]
    simp only [boundedLikelihood,pow_two,← Real.exp_add]
    congr 1
    ring
  have hb : ∀ᵐ ω ∂μ, (boundedLikelihood hB T f ω)^2 ≤
      Real.exp E * boundedLikelihood hB T g ω := by
    filter_upwards [heq,hE] with ω he henergy
    rw [he,mul_comm (Real.exp E)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr henergy) (Real.exp_pos _).le
  have hi : Integrable (fun ω ↦ (boundedLikelihood hB T f ω)^2) μ := by
    apply (hG.1.const_mul (Real.exp E)).mono'
      ((boundedLikelihood_measurable hB T f).pow_const 2).aestronglyMeasurable
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (boundedLikelihood hB T f ω))]
    exact hω
  have hmean : (∫ ω, (boundedLikelihood hB T f ω-1)^2 ∂μ) =
      (∫ ω, (boundedLikelihood hB T f ω)^2 ∂μ)-1 := by
    calc
      _ = ∫ ω, ((boundedLikelihood hB T f ω)^2-
          2*boundedLikelihood hB T f ω)+1 ∂μ := by congr 1; funext ω; ring
      _ = (∫ ω, (boundedLikelihood hB T f ω)^2-
          2*boundedLikelihood hB T f ω ∂μ)+(∫ _ω, (1 : ℝ) ∂μ) :=
        integral_add (f := fun ω ↦ (boundedLikelihood hB T f ω)^2-
          2*boundedLikelihood hB T f ω) (g := fun _ ↦ (1 : ℝ))
            (hi.sub (hL.1.const_mul 2)) (integrable_const (1 : ℝ))
      _ = _ := by
        rw [integral_sub hi (hL.1.const_mul 2),integral_const_mul,hL.2]
        simp
        ring
  refine ⟨hi,?_⟩
  rw [hmean]
  have hh := integral_mono_ae hi (hG.1.const_mul (Real.exp E)) hb
  rw [integral_const_mul,hG.2,mul_one] at hh
  linarith

end
end MindFormal.A695LearningValue
