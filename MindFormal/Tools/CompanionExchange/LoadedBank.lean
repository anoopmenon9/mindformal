import MindFormal.Tools.CompanionExchange.RandomBank

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω}

/-- The complete unchanged-mean, covariance and possibly singular support
conclusion for a finite constant value loading. -/
structure ValueStatistics (μ : Measure Ω) (Γ : I → J → ℝ) (q : ℝ)
    (V : Ω → I → ℝ) : Prop where
  clock_positive : 0 < q
  square_integrable : ∀ i, MemLp (fun ω ↦ V ω i) 2 μ
  centered : ∀ i, (∫ ω, V ω i ∂μ) = 0
  covariance : ∀ i k, cov[fun ω ↦ V ω i, fun ω ↦ V ω k; μ] =
    q * ∑ j, Γ i j * Γ k j
  support : (μ.map V).support = Set.range (matrixLoading Γ)

theorem ValueStatistics.congr {Γ : I → J → ℝ} {q : ℝ} {V W : Ω → I → ℝ}
    (h : ValueStatistics μ Γ q V) (he : V =ᵐ[μ] W) : ValueStatistics μ Γ q W := by
  refine ⟨h.clock_positive, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (memLp_congr_ae (he.mono fun ω hw ↦ congrFun hw i)).mp
      (h.square_integrable i)
  · intro i
    exact (integral_congr_ae (he.mono fun ω hw ↦ congrFun hw i)).symm.trans (h.centered i)
  · intro i k
    exact (covariance_ae_congr (he.mono fun ω hw ↦ congrFun hw i)
      (he.mono fun ω hw ↦ congrFun hw k)).symm.trans (h.covariance i k)
  · rw [← Measure.map_congr he]
    exact h.support

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Arbitrary finite constant loadings, including every singular loading,
inherit their exact linear range as support. Independence is required
only between the actual subsystem path and the original source bank. -/
theorem loadedBank_statistics [Finite I] (hB : BrownianFiltration μ ℱ B)
    {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) {H : ℝ≥0} (hH : 0 < H)
    (X : Ω → C1Presence H) (hX : Measurable X)
    (hi : IndepFun X (sourceBank hB) μ) (Γ : I → J → ℝ) :
    ValueStatistics μ Γ (meanClock η τ H X μ)
      (fun ω ↦ matrixLoading Γ (randomBank hB η τ H X ω)) := by
  obtain ⟨hq, hF, hm, hc, hs⟩ := independentBank_statistics hB hη hτ hH X hX hi
  refine ⟨hq, ?_, ?_, loaded_covariance _ hF _ hc Γ, ?_⟩
  · intro i
    simp_rw [matrixLoading_apply]
    exact memLp_finsetSum _ (fun j _ ↦ (hF j).const_mul (Γ i j))
  · intro i
    simp_rw [matrixLoading_apply]
    rw [integral_finsetSum _ (fun j _ ↦
      ((hF j).const_mul (Γ i j)).integrable (by norm_num))]
    simp_rw [integral_const_mul, hm, mul_zero]
    exact Finset.sum_const_zero
  · apply linear_image_support _ ?_ hs
    exact (codedBank_measurable η τ H).comp
      (f := fun ω ↦ (X ω, sourceBank hB ω))
      (hX.prodMk (sourceBank_measurable hB))

end
end MindFormal.CompanionExchange
