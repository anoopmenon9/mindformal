import MindFormal.Tools.ScalarExit.PrefixRiemann
import MindFormal.Tools.ScalarExit.ConstantVariation
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration MathFin.QuadraticVariationL2 MathFin.ItoIntegralBrownian
open MathFin.AdaptedDrift MathFin.ItoFormulaAdapted
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Continuous functions of an adapted continuous scalar path are predictable. -/
theorem continuous_path_predictable (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (f : ℝ → ℝ) (hf : Continuous f) :
    IsStronglyPredictable ℱ (fun t ω ↦ f (X t ω)) :=
  StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (fun t ↦ hf.comp_stronglyMeasurable (hXa t))
    (fun ω _ ↦ (hf.comp (hXc ω)).continuousWithinAt)

/-- Scalar Itô at a deterministic prefix, with constant source loading and a
bounded continuous adapted drift. The common-filtration proof is obtained from
the vendored pathwise Taylor identity, not a reflected-state Dynkin premise. -/
theorem constant_ito_prefix (hB : BrownianFiltration μ ℱ B) (j : J)
    (b X : ℝ≥0 → Ω → ℝ) (hba : StronglyAdapted ℱ b)
    (hbc : ∀ ω, Continuous fun t ↦ b t ω) {Cb : ℝ} (hbb : ∀ t ω, |b t ω| ≤ Cb)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (x₀ σ : ℝ) (hX : ∀ t ω, X t ω = x₀+driftPath b t ω+σ*B j t ω)
    (f f' f'' : ℝ → ℝ) (hf : ∀ z, HasDerivAt f (f' z) z)
    (hf' : ∀ z, HasDerivAt f' (f'' z) z) (hf'' : Continuous f'')
    {C₁ C₂ : ℝ} (h₁ : ∀ z, |f' z| ≤ C₁) (h₂ : ∀ z, |f'' z| ≤ C₂)
    {T U : ℝ≥0} (hUT : U ≤ T) :
    (fun ω ↦ f (X U ω)-f (X 0 ω)) =ᵐ[μ] fun ω ↦
      itoAt hB j T U (mulWeight T (fun t ω ↦ f' (X t ω)*σ)
        (continuous_path_predictable X hXa hXc (fun z ↦ f' z*σ)
          ((Differentiable.continuous fun z ↦ (hf' z).differentiableAt).mul_const σ))
        (fun t ω ↦ by simpa only [abs_mul] using
          mul_le_mul_of_nonneg_right (h₁ (X t ω)) (abs_nonneg σ)) (unitClass T)) ω
      + ∫ t in Ioc 0 U, (f' (X t ω)*b t ω + (1/2:ℝ)*f'' (X t ω)*σ^2)
          ∂MathFin.ItoIntegralL2.timeMeasure := by
  have hf'c : Continuous f' := Differentiable.continuous fun z ↦ (hf' z).differentiableAt
  let w := fun t ω ↦ f' (X t ω)*σ
  have hwp := continuous_path_predictable X hXa hXc (fun z ↦ f' z*σ) (hf'c.mul_const σ)
  have hwb (t) (ω) : |w t ω| ≤ C₁*|σ| := by
    simpa only [w,abs_mul] using mul_le_mul_of_nonneg_right (h₁ (X t ω)) (abs_nonneg σ)
  have hM := source_prefix_riemann hB j hUT w hwp hwb
    (fun ω ↦ ((hf'c.comp (hXc ω)).mul_const σ).continuousOn)
  have hW := bounded_drift_weighted_qv hB j b hba hbc hbb
    (fun t ω ↦ f'' (X t ω)) (fun t ↦ hf''.comp_stronglyMeasurable (hXa t))
    (fun ω ↦ hf''.comp (hXc ω)) ((abs_nonneg _).trans (h₂ 0))
    (fun t ω ↦ h₂ (X t ω)) x₀ σ U
  have hQ := bounded_drift_weighted_qv hB j b hba hbc hbb
    (fun _ _ ↦ (1:ℝ)) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ continuous_const) (by norm_num : (0:ℝ) ≤ 1)
    (fun _ _ ↦ by norm_num) x₀ σ U
  have he : (fun t ω ↦ x₀+driftPath b t ω+σ*B j t ω) = X :=
    funext fun t ↦ funext fun ω ↦ (hX t ω).symm
  rw [he] at hW hQ
  obtain ⟨n₁,hn₁,h1⟩ := hM.exists_seq_tendsto_ae
  obtain ⟨n₂,hn₂,h2⟩ := exists_seq_tendsto_ae_comp hW hn₁
  obtain ⟨n₃,hn₃,h3⟩ := exists_seq_tendsto_ae_comp hQ (hn₁.comp hn₂)
  have hν : Tendsto (fun n ↦ n₁ (n₂ (n₃ n))) atTop atTop :=
    hn₁.tendsto_atTop.comp (hn₂.tendsto_atTop.comp hn₃.tendsto_atTop)
  filter_upwards [h1,h2,h3] with ω h1ω h2ω h3ω
  have hm := h1ω.comp (hn₂.tendsto_atTop.comp hn₃.tendsto_atTop)
  have hm' : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n₁ (n₂ (n₃ n))),
      f' (X (unifPart U (n₁ (n₂ (n₃ n))) k) ω)*
        (σ*B j (unifPart U (n₁ (n₂ (n₃ n))) (k+1)) ω-
          σ*B j (unifPart U (n₁ (n₂ (n₃ n))) k) ω)) atTop (𝓝 (itoAt hB j T U (mulWeight T w hwp hwb (unitClass T)) ω)) := by
    convert hm using 1
    funext n
    apply Finset.sum_congr rfl
    intro k _
    dsimp [w]
    ring
  have key := ito_formula_of_tendsto U hf hf' hf''
    (x := fun t ↦ X t ω) (a := fun t ↦ driftPath b t ω) (m := fun t ↦ σ*B j t ω)
    (fun t ↦ hX t ω) (hXc ω).continuousOn hν
    ((tendsto_sum_mul_driftPath_sub hbc hbb U ω (g := fun t ↦ f' (X t ω))
      (hf'c.comp (hXc ω)).continuousOn (fun t ↦ h₁ (X t ω))).comp hν)
    hm' (h2ω.comp hn₃.tendsto_atTop)
    ((Tendsto.eventually_lt_const (lt_add_one _) h3ω).mono fun n hn ↦ by
      simpa only [weightedSum,one_mul,Function.comp_apply] using hn.le)
  have hi₁ : IntegrableOn (fun t ↦ f' (X t ω)*b t ω) (Ioc 0 U) MathFin.ItoIntegralL2.timeMeasure :=
    (((hf'c.comp (hXc ω)).mul (hbc ω)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi₂ : IntegrableOn (fun t ↦ f'' (X t ω)) (Ioc 0 U) MathFin.ItoIntegralL2.timeMeasure :=
    ((hf''.comp (hXc ω)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_add hi₁ ((hi₂.const_mul _).mul_const _),integral_mul_const,integral_const_mul]
  change _ = _
  linarith [key]

end
end MindFormal.ScalarExit
