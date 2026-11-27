import MindFormal.Tools.ScalarExit.Battery
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators NNReal

/-- The explicit OC1.18 radius, derived from the pinned conditional
sub-Gaussian tail. This law may be the pushforward of the original records,
so completion of the original Brownian ground need not be standard Borel. -/
theorem observed_battery {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (adapted : StronglyAdapted ℱ X)
    (range : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc (-1/2:ℝ) 1)
    {n : ℕ} (hn : 0<n) {m ε : ℝ} (hε : 0<ε) (hε1 : ε<1)
    (margin : ∀ i < n, ∀ᵐ ω ∂μ, m ≤ priorMean μ ℱ X i ω) :
    1-ε ≤ μ.real {ω | m-(3/2)*Real.sqrt (Real.log (1/ε)/(2*n)) ≤
      (∑ i ∈ Finset.range n,X i ω)/(n:ℝ)} := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (1/ε) := Real.log_nonneg ((one_le_div hε).mpr hε1.le)
  let δ := (3/2)*Real.sqrt (Real.log (1/ε)/(2*n))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have htail := report_battery_tail μ ℱ X adapted range n hδ margin
  have he : -((n:ℝ)*δ)^2/(2*((n:ℝ)*(9/16)))= -(Real.log (1/ε)) := by
    dsimp [δ]
    have hs := Real.sq_sqrt (div_nonneg hlog (by positivity : 0 ≤ 2*(n:ℝ)))
    rw [mul_pow,mul_pow,hs]
    field_simp
    ring
  rw [he,Real.exp_neg,Real.exp_log (by positivity : (0:ℝ)<1/ε),one_div,inv_inv] at htail
  let bad := {ω | (∑ i ∈ Finset.range n,X i ω) ≤ (n:ℝ)*(m-δ)}
  have hm : MeasurableSet bad := by
    apply measurableSet_le _ measurable_const
    exact Finset.measurable_sum _ fun i _ ↦ ((adapted i).mono (ℱ.le i)).measurable
  have hmass : 1-ε ≤ μ.real badᶜ := by rw [measureReal_compl hm]; simpa using sub_le_sub_left htail 1
  apply hmass.trans
  apply measureReal_mono (μ := μ)
  intro ω hω
  have hh : (n:ℝ)*(m-δ) < ∑ i ∈ Finset.range n,X i ω := not_le.mp hω
  apply (le_div_iff₀ hnR).mpr
  simpa only [δ,mul_comm] using hh.le

/-- A uniform conditional population bound supplies the centered process's
mean bound through the conditional kernel identity; no iid premise is used. -/
theorem prior_mean_from_conditional_laws {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hi : ∀ i, Integrable (X i) μ)
    {n : ℕ} {m : ℝ} (first : m ≤ ∫ ω,X 0 ω ∂μ)
    (conditional : ∀ i, i+1<n → ∀ᵐ ω ∂μ.trim (ℱ.le i),
      m ≤ ∫ z,X (i+1) z ∂condExpKernel μ (ℱ i) ω) :
    ∀ i<n, ∀ᵐ ω ∂μ, m ≤ priorMean μ ℱ X i ω := by
  intro i hn
  cases i with
  | zero => exact Filter.Eventually.of_forall fun _ ↦ first
  | succ i =>
    apply ae_of_ae_trim (ℱ.le i)
    filter_upwards [conditional i hn,condExp_ae_eq_trim_integral_condExpKernel (ℱ.le i) (hi (i+1))]
      with ω hω he
    simpa only [priorMean,he] using hω

end
end MindFormal.ScalarExit
