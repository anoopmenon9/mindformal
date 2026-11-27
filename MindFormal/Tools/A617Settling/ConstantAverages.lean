import MindFormal.Tools.A617Settling.BoundedPointwise
import MindFormal.Tools.A617Settling.GeneratingTests
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Constant empirical values on a determining family force ergodicity. -/
namespace MindFormal.A617Settling.ErgodicComponents
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open A617Market.ErgodicAverage
attribute [local instance] Classical.propDecidable Classical.decEq
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

theorem mean_of_average_limit {T : S → S} {f : S → ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hf : Measurable f) {C c : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)) :
    (∫ x, f x ∂μ) = c := by
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  have hcomp (k : ℕ) : (∫ x, f (T^[k] x) ∂μ) = ∫ x, f x ∂μ := by
    calc
      _ = ∫ x, f x ∂μ.map (T^[k]) :=
        (integral_map (hT.iterate k).measurable.aemeasurable hf.aestronglyMeasurable).symm
      _ = _ := by rw [(hT.iterate k).map_eq]
  have hav (n : ℕ) : (∫ x, birkhoffAverage ℝ T f (n+1) x ∂μ) = ∫ x, f x ∂μ := by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum]
    · simp only [hcomp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    · intro k _
      exact (hT.iterate k).integrable_comp_of_integrable hi
  have hh := tendsto_integral_of_dominated_convergence (fun _ : S ↦ C)
    (fun n ↦ (average_measurable hT.measurable hf (n+1)).aestronglyMeasurable)
    (integrable_const C)
    (fun n ↦ .of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using average_bound T f hC hb (n+1) x)
    (hl.mono fun _ hx ↦ hx.comp (tendsto_add_atTop_nat 1))
  simp only [hav, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul] at hh
  exact tendsto_nhds_unique tendsto_const_nhds hh

theorem ergodic_of_constant_tests [MeasurableSpace.CountablyGenerated S]
    {T : S → S} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (z : Finset ℕ → ℝ) (hz : ∀ F, ∀ᵐ x ∂μ, upper T (test S F) x = z F) : Ergodic T μ := by
  apply Ergodic.of_preimage_eq hT
  intro E hE hTE
  apply eventuallyEmptyOrUniv_iff.mpr
  by_cases he0 : μ E = 0
  · right
    rw [ae_iff]
    convert he0 using 1
    congr 1
    ext x
    simp
  · left
    let ν := μ[|E]
    have : IsProbabilityMeasure ν := cond_isProbabilityMeasure he0
    have hν : MeasurePreserving T ν ν := by
      apply MeasurePreserving.smul_measure
      convert hT.restrict_preimage hE using 1
      rw [hTE]
    have heq : ν = μ := by
      apply measure_eq_of_test_integrals S
      intro F
      have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T (test S F) n x) atTop
          (𝓝 (z F)) := by
        filter_upwards [bounded_pointwise hT (test_measurable S F) zero_le_one (test_bound S F),
          hz F] with x hx he
        rwa [he] at hx
      exact (mean_of_average_limit hν (test_measurable S F) zero_le_one (test_bound S F)
        (cond_absolutelyContinuous.ae_le hlim)).trans
          (mean_of_average_limit hT (test_measurable S F) zero_le_one (test_bound S F) hlim).symm
    have hzero : μ Eᶜ = 0 := by
      rw [← heq]
      simp [ν, cond_apply hE]
    rw [ae_iff]
    change μ Eᶜ = 0
    exact hzero

end
end MindFormal.A617Settling.ErgodicComponents
