import MindFormal.Tools.ScalarExit.ConstantIto
import MindFormal.Tools.ScalarExit.StoppedPath
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The deterministic-prefix identities agree on one continuous martingale,
and therefore hold simultaneously at all times up to T. Its stopped mean is
proved through the existing cut-integrand identity. -/
theorem constant_ito_process (hB : BrownianFiltration μ ℱ B) (j : J)
    (b X : ℝ≥0 → Ω → ℝ) (hba : StronglyAdapted ℱ b)
    (hbc : ∀ ω, Continuous fun t ↦ b t ω) {Cb : ℝ} (hbb : ∀ t ω, |b t ω| ≤ Cb)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (x₀ σ : ℝ) (hX : ∀ t ω, X t ω = x₀+MathFin.AdaptedDrift.driftPath b t ω+σ*B j t ω)
    (f f' f'' : ℝ → ℝ) (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : ∀ z, HasDerivAt f' (f'' z) z) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (h₁ : ∀ z, |f' z| ≤ C₁) (h₂ : ∀ z, |f'' z| ≤ C₂) (T : ℝ≥0) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M ℱ μ ∧
      (∀ (τ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ τ → ∀ t,
        ∫ ω, stoppedProcess M τ t ω ∂μ = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, f (X t ω)-f (X 0 ω) = M t ω+
        ∫ s in Ioc 0 t, (f' (X s ω)*b s ω+(1/2:ℝ)*f'' (X s ω)*σ^2)
          ∂MathFin.ItoIntegralL2.timeMeasure := by
  have hfc : Continuous f := Differentiable.continuous fun z ↦ (hf z).differentiableAt
  have hf'c : Continuous f' := Differentiable.continuous fun z ↦ (hf' z).differentiableAt
  let w := fun t ω ↦ f' (X t ω)*σ
  have hwp := continuous_path_predictable X hXa hXc (fun z ↦ f' z*σ) (hf'c.mul_const σ)
  have hwb (t) (ω) : |w t ω| ≤ C₁*|σ| := by
    simpa only [w,abs_mul] using mul_le_mul_of_nonneg_right (h₁ (X t ω)) (abs_nonneg σ)
  let fL := mulWeight T w hwp hwb (unitClass (ℱ := ℱ) (μ := μ) T)
  let M := itoCont B j T fL
  let G := fun t ω ↦ f' (X t ω)*b t ω+(1/2:ℝ)*f'' (X t ω)*σ^2
  have hGc (ω) : Continuous fun t ↦ G t ω :=
    ((hf'c.comp (hXc ω)).mul (hbc ω)).add (((hf''.comp (hXc ω)).const_mul (1/2)).mul_const _)
  have hGb (t) (ω) : |G t ω| ≤ C₁*Cb+(1/2:ℝ)*C₂*σ^2 := by
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul]
      exact mul_le_mul (h₁ _) (hbb t ω) (abs_nonneg _) ((abs_nonneg _).trans (h₁ 0))
    · simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),abs_pow,sq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₂ _) (by norm_num : (0:ℝ) ≤ 1/2)) (sq_nonneg _)
  have he (t : ℝ≥0) : (fun ω ↦ f (X (min t T) ω)-f (X 0 ω)) =ᵐ[μ]
      fun ω ↦ M t ω+MathFin.AdaptedDrift.driftPath G (min t T) ω := by
    have hp := constant_ito_prefix hB j b X hba hbc hbb hXa hXc x₀ σ hX f f' f'' hf hf' hf'' h₁ h₂ (min_le_right t T)
    filter_upwards [hp,itoCont_version hB j T fL t] with ω hpω hvω
    exact hpω.trans (congrArg (·+MathFin.AdaptedDrift.driftPath G (min t T) ω) hvω.symm)
  have hall := ae_forall_eq_of_continuous
    (.of_forall fun ω ↦ ((hfc.comp (hXc ω)).comp (continuous_id.min continuous_const)).sub continuous_const)
    ((itoCont_continuous hB j T fL).mono fun ω hm ↦ hm.add
      ((MathFin.AdaptedDrift.continuous_driftPath hGc hGb ω).comp (continuous_id.min continuous_const))) he
  refine ⟨M,scalar_integral_martingale hB j T fL,?_,?_⟩
  · intro τ hτ t
    exact integral_stopped_zero hB j T t fL hτ
  · filter_upwards [hall] with ω hω t ht
    simpa only [Function.comp_apply,Pi.sub_apply,Pi.add_apply,id_eq,min_eq_left ht,M,G,MathFin.AdaptedDrift.driftPath] using hω t

end
end MindFormal.ScalarExit
