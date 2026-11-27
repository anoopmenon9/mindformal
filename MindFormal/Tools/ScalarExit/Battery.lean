import MindFormal.Tools.ScalarExit.ConditionalHoeffding
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory BigOperators NNReal

/-- OC1.18's martingale difference is formed from each conditional mean
on the preceding record, including the unconditional first report. -/
def priorMean {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ ∫ ω, X 0 ω ∂μ
  | i+1 => μ[X (i+1) | ℱ i]

/-- The source's half-range binary residual has conditional variance proxy
9/16. This is derived from its bounds, without independent trials. -/
theorem report_battery_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (adapted : StronglyAdapted ℱ X)
    (range : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc (-1/2:ℝ) 1)
    (n : ℕ) {m δ : ℝ} (hδ : 0 ≤ δ)
    (margin : ∀ i < n, ∀ᵐ ω ∂μ, m ≤ priorMean μ ℱ X i ω) :
    μ.real {ω | (∑ i ∈ Finset.range n, X i ω) ≤ (n:ℝ)*(m-δ)} ≤
      Real.exp (-((n:ℝ)*δ)^2/(2*((n:ℝ)*(9/16)))) := by
  let Y := fun i ω ↦ priorMean μ ℱ X i ω-X i ω
  have hY : StronglyAdapted ℱ Y := by
    intro i
    cases i with
    | zero => exact stronglyMeasurable_const.sub (adapted 0)
    | succ i => exact (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ i))).sub (adapted _)
  have h0 : HasSubgaussianMGF (Y 0) (9/16) μ := by
    have hm := ((adapted 0).mono (ℱ.le 0)).measurable
    have hi : Integrable (X 0) μ := Integrable.of_mem_Icc _ _ hm.aemeasurable (range 0)
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (measurable_const.sub hm).aemeasurable
      ((range 0).mono fun ω hω ↦ (show (∫ z,X 0 z ∂μ)-X 0 ω ∈
        Icc ((∫ z,X 0 z ∂μ)-1) ((∫ z,X 0 z ∂μ)+1/2) from
        ⟨by linarith [hω.2],by linarith [hω.1]⟩))
      (by change (∫ x, (∫ z,X 0 z ∂μ)-X 0 x ∂μ)=0; rw [integral_sub (integrable_const _) hi,integral_const]; simp)
    have hw : ((∫ z,X 0 z ∂μ)+1/2)-((∫ z,X 0 z ∂μ)-1)=(3/2:ℝ) := by ring
    rw [hw] at h
    norm_num at h
    exact h
  have hs (i : ℕ) : HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) (9/16) μ := by
    have h := conditional_bounded_subgaussian μ (ℱ.le i) (X (i+1))
      (((adapted _).mono (ℱ.le _)).measurable) (range _)
    norm_num at h
    exact h
  have hb := measure_sum_ge_le_of_hasCondSubgaussianMGF (cY := fun _ ↦ 9/16) (μ := μ) hY h0 n
    (fun i _ ↦ hs i) (mul_nonneg (Nat.cast_nonneg n) hδ)
  have hinc : {ω | (∑ i ∈ Finset.range n, X i ω) ≤ (n:ℝ)*(m-δ)} ≤ᵐ[μ]
      {ω | (n:ℝ)*δ ≤ ∑ i ∈ Finset.range n,Y i ω} := by
    have hall : ∀ᵐ ω ∂μ, ∀ i, i<n → m ≤ priorMean μ ℱ X i ω :=
      ae_all_iff.mpr fun i ↦ by
        by_cases hi : i<n
        · exact (margin i hi).mono fun _ h _ ↦ h
        · exact Filter.Eventually.of_forall fun _ h ↦ (hi h).elim
    filter_upwards [hall] with ω hω hx
    have hsum := Finset.sum_le_sum (s := Finset.range n)
      (fun i hi ↦ hω i (Finset.mem_range.mp hi))
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
    dsimp only [Y]
    rw [Finset.sum_sub_distrib]
    linarith
  apply (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hinc)).trans
  convert hb using 1 <;> norm_num [measureReal_def]

end
end MindFormal.ScalarExit
