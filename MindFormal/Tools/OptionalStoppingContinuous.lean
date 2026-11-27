import MindFormal.Tools.BrownianStopping
import Mathlib.Probability.Martingale.Basic
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! Optional sampling for continuous martingales on an arbitrary filtration, with an integrable
path supremum bound. The proof is independent of any Brownian or Markov-process assumption. -/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function BrownianFiltration
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

omit [IsFiniteMeasure μ] in
theorem measurable_martingale_upperTime (hM : Martingale M ℱ μ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) (n : ℕ) :
    Measurable (fun ω ↦ M (upperTime n (τ ω)) ω) := by
  have hm : Measurable (fun z : ℕ × Ω ↦ M ((z.1 : ℝ≥0) / (n + 1)) z.2) :=
    measurable_from_prod_countable_right (α := ℕ) (β := Ω) fun k ↦
      (hM.stronglyMeasurable ((k : ℝ≥0) / (n + 1))).measurable.mono (ℱ.le _) le_rfl
  simpa only [upperTime, Nat.cast_add, Nat.cast_one, Function.comp_def, id_eq] using
    hm.comp ((measurable_upperIndex n hτ).prodMk measurable_id)

theorem upperTime_le_add_one (n : ℕ) (t : ℝ≥0) : upperTime n t ≤ t + 1 := by
  have hfrac : (1 : ℝ) / (n + 1) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
    simp only [one_mul]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact_mod_cast (upperTime_le n t).trans (by linarith : (t : ℝ) + 1 / (n + 1) ≤ t + 1)

/-- Equality of stopped set integrals for a bounded stopping time. The integrable bound may be
random, so square-integrable martingales with an integrable path maximum are included. -/
theorem setIntegral_optional_stopping (hM : Martingale M ℱ μ)
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t ↦ M t ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) {T : ℝ≥0}
    (hbound : ∀ ω, τ ω ≤ T) {G : Ω → ℝ} (hG : Integrable G μ)
    (hdom : ∀ᵐ ω ∂μ, ∀ t ≤ T + 1, ‖M t ω‖ ≤ G ω)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    (∫ ω in A, M (τ ω) ω ∂μ) = ∫ ω in A, M T ω ∂μ := by
  let U := T + 1
  have hround (n) (ω) : upperTime n (τ ω) ≤ U :=
    (upperTime_le_add_one n (τ ω)).trans (add_le_add (hbound ω) le_rfl)
  let S := fun n k ↦ A ∩ {ω | upperIndex n (τ ω) = k}
  have hmF (n k : ℕ) : MeasurableSet[ℱ ((k : ℝ≥0) / (n + 1))] (S n k) :=
    measurableSet_upperIndex_slice hτ hA n k
  have hm (n k) : MeasurableSet (S n k) := ℱ.le _ _ (hmF n k)
  have hdis (n) : Pairwise (Disjoint on S n) := by
    intro k l hkl
    exact disjoint_left.mpr fun ω h1 h2 ↦ hkl (h1.2.symm.trans h2.2)
  have hcov (n) : (⋃ k, S n k) = A := by ext ω; simp [S]
  have hi (n) : Integrable (fun ω ↦ M (upperTime n (τ ω)) ω) μ :=
    hG.mono' (measurable_martingale_upperTime hM hτ n).aestronglyMeasurable
      (hdom.mono fun ω hω ↦ hω _ (hround n ω))
  have hslice (n k : ℕ) : (∫ ω in S n k, M (upperTime n (τ ω)) ω ∂μ) =
      ∫ ω in S n k, M U ω ∂μ := by
    by_cases hk : (k : ℝ≥0) / (n + 1) ≤ U
    · calc
        _ = ∫ ω in S n k, M ((k : ℝ≥0) / (n + 1)) ω ∂μ := by
          apply setIntegral_congr_fun (hm n k)
          intro ω hω
          have he : upperIndex n (τ ω) = k := hω.2
          simp only [upperTime, he]
        _ = _ := hM.setIntegral_eq hk (hmF n k)
    · have he : S n k = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro ω hω
        have h := hround n ω
        rw [upperTime, hω.2] at h
        exact hk h
      simp only [he, Measure.restrict_empty, integral_zero_measure]
  have hn (n) : (∫ ω in A, M (upperTime n (τ ω)) ω ∂μ) = ∫ ω in A, M U ω ∂μ := by
    rw [← hcov n, integral_iUnion (hm n) (hdis n) (hi n).integrableOn,
      integral_iUnion (hm n) (hdis n) (hM.integrable U).integrableOn]
    exact tsum_congr (hslice n)
  have hlim : ∀ᵐ ω ∂μ.restrict A, Tendsto (fun n ↦ M (upperTime n (τ ω)) ω)
      atTop (𝓝 (M (τ ω) ω)) :=
    (ae_restrict_of_ae hc).mono fun ω hω ↦ (hω.tendsto _).comp (tendsto_upperTime (τ ω))
  have hD := tendsto_integral_of_dominated_convergence G
    (fun n ↦ (measurable_martingale_upperTime hM hτ n).aestronglyMeasurable.restrict)
    hG.integrableOn (fun n ↦ ae_restrict_of_ae (hdom.mono fun ω hω ↦ hω _ (hround n ω))) hlim
  have hconst : Tendsto (fun n ↦ ∫ ω in A, M (upperTime n (τ ω)) ω ∂μ) atTop
      (𝓝 (∫ ω in A, M U ω ∂μ)) := by simp_rw [hn]; exact tendsto_const_nhds
  have hAT : MeasurableSet[ℱ T] A := by
    simpa only [WithTop.coe_le_coe, hbound, mem_ofPred_eq, ofPred_true, inter_univ] using hA.2 T
  exact (tendsto_nhds_unique hD hconst).trans
    (hM.setIntegral_eq (show T ≤ U from le_add_of_nonneg_right zero_le) hAT).symm

/-- Conditional optional sampling. Continuous adapted paths make the stopped value measurable
in the stopped information; the displayed integrable bound proves its integrability. -/
theorem condExp_optional_stopping (hM : Martingale M ℱ μ)
    (hc : ∀ ω, Continuous (fun t ↦ M t ω)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) {T : ℝ≥0}
    (hbound : ∀ ω, τ ω ≤ T) {G : Ω → ℝ} (hG : Integrable G μ)
    (hdom : ∀ᵐ ω ∂μ, ∀ t ≤ T + 1, ‖M t ω‖ ≤ G ω) :
    μ[M T | hτ.measurableSpace] =ᵐ[μ] fun ω ↦ M (τ ω) ω := by
  have hm : Measurable[hτ.measurableSpace] (fun ω ↦ M (τ ω) ω) := by
    have h := measurable_stoppedValue (hM.stronglyAdapted.isStronglyProgressive_of_continuous hc) hτ
    change Measurable[hτ.measurableSpace] (fun ω ↦ M (τ ω) ω) at h
    exact h
  have hi : Integrable (fun ω ↦ M (τ ω) ω) μ :=
    hG.mono' (hm.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable
      (hdom.mono fun ω hω ↦ hω _ ((hbound ω).trans (le_add_of_nonneg_right zero_le)))
  exact (ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (hM.integrable T)
    (fun _ _ _ ↦ hi.integrableOn)
    (fun _ hA _ ↦ setIntegral_optional_stopping hM (Eventually.of_forall hc) hτ hbound hG hdom hA)
    hm.stronglyMeasurable.aestronglyMeasurable).symm

end
end MindFormal
