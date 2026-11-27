import MindFormal.Chapters.Ch12.LeadConfidence.Residuals
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration Transactions
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A constant primitive matrix yields the stopped residual bracket on the
original experiment, including arbitrary dependence through its stopping time. -/
theorem constant_comparison_bracket (E : StateExperiment Ω N n T Λ J)
    (K : ConstantInstanceNoise E.mind) (c : CoordinateIndex (Fin N) n T Λ)
    (β : J → ℝ) (τ : Ω → WithTop ℝ≥0) {H : ℝ≥0} (hH : H ≤ E.horizon)
    {σ : ℝ} (size : (∑ j,(K.matrix c j-β j)^2) ≤ σ^2) :
    ∀ᵐ ω ∂E.ground.μ, comparisonBracket E (coordinateRead c)
      (fun j ↦ haveI := E.ground.probability; constRow E.horizon (β j)) τ H ω ≤
        ENNReal.ofReal (σ^2*H) := by
  have := E.ground.probability
  have hf (j : J) : ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ t ∂(MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 E.horizon)),
        constRow (ℱ := E.ground.filtration) (μ := E.ground.μ) E.horizon (β j) (t,ω)=β j := by
    apply ae_ae_of_ae_predMeasure (ℱ := E.ground.filtration) (μ := E.ground.μ) (T := E.horizon)
      (P := fun z ↦ constRow (ℱ := E.ground.filtration) (μ := E.ground.μ) E.horizon (β j) z=β j)
    · let : MeasurableSpace (ℝ≥0×Ω) := E.ground.filtration.predictable
      exact measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const
    · exact coeFn_constRow E.horizon (β j)
  filter_upwards [ae_all_iff.mpr hf] with ω hω
  apply sqIntegral_le_of_path _ ω
  have ha := ae_all_iff.mpr hω
  have ha' := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hH) ha
  filter_upwards [ha'] with t ht
  by_cases hs : (t,ω) ∈ stopSet τ
  · have hid (j : J) : (stopSet τ).indicator
        (fun q ↦ (∑ k,coordinateRead c k*E.ownLoading q.2 q.1 k j)-
          constRow (ℱ := E.ground.filtration) (μ := E.ground.μ) E.horizon (β j) q) (t,ω)=
          K.matrix c j-β j := by
      rw [indicator_of_mem hs,coordinate_read_sum,ht j]
      change E.mind.amplitude _ c j-β j=_
      rw [K.constant]
    simpa only [hid] using size
  · simp only [indicator_of_notMem hs,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      Finset.sum_const_zero]
    positivity

end
end MindFormal.LeadConfidence
