import MindFormal.Tools.GroupsWorld.RowStopping
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Euclidean maximal estimates for finitely many original loading rows.
The sum over state coordinates introduces no source-cardinality constant. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology symmDiff
open ItoFiltration

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype I] [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem lintegral_iSup_sum_sq_le {D : I → ℝ≥0 → Ω → ℝ}
    (hm : ∀ i t, Measurable (D i t))
    (hc : ∀ i, ∀ᵐ ω ∂μ, Continuous fun t ↦ D i t ω) (T : ℝ≥0) :
    (∫⁻ ω, ⨆ t ≤ T, ∑ i, ‖D i t ω‖ₑ ^ 2 ∂μ)
      ≤ ∑ i, ∫⁻ ω, (⨆ t ≤ T, ‖D i t ω‖ₑ) ^ 2 ∂μ := by
  calc
    _ ≤ ∫⁻ ω, ∑ i, (⨆ t ≤ T, ‖D i t ω‖ₑ) ^ 2 ∂μ := by
      apply lintegral_mono
      intro ω
      refine iSup₂_le fun t ht ↦ Finset.sum_le_sum fun i _ ↦ ?_
      exact pow_le_pow_left₀ bot_le
        (le_iSup₂ (f := fun t (_ : t ≤ T) ↦ ‖D i t ω‖ₑ) t ht) 2
    _ = _ := lintegral_finsetSum' _ fun i _ ↦
      runningMaxSq_aemeasurable (hm i) (hc i) T

/-- GW1's finite-source difference estimate in the sum of squared state
coordinates, retaining correlated rows on the original common ground. -/
theorem finiteRows_maximal [DecidableEq J] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : I → J → Lp ℝ 2 (predMeasure ℱ μ T)) (s u : Finset J) :
    (∫⁻ ω, ⨆ t ≤ T, ∑ i,
      ‖finiteIntegral B T (f i) s t ω - finiteIntegral B T (f i) u t ω‖ₑ ^ 2 ∂μ)
      ≤ 4 * ∑ i, ENNReal.ofReal (∑ j ∈ s ∆ u, ‖f i j‖ ^ 2) := by
  have hm : ∀ i t, Measurable fun ω ↦
      finiteIntegral B T (f i) s t ω - finiteIntegral B T (f i) u t ω := fun i t ↦
    (((finiteIntegral_martingale hB T (f i) s).stronglyAdapted t).mono
      (ℱ.le t)).measurable.sub
      (((finiteIntegral_martingale hB T (f i) u).stronglyAdapted t).mono
        (ℱ.le t)).measurable
  have hc : ∀ i, ∀ᵐ ω ∂μ, Continuous fun t ↦
      finiteIntegral B T (f i) s t ω - finiteIntegral B T (f i) u t ω := by
    intro i
    filter_upwards [finiteIntegral_continuous hB T (f i) s,
      finiteIntegral_continuous hB T (f i) u] with ω hs hu
    exact hs.sub hu
  exact (lintegral_iSup_sum_sq_le hm hc T).trans
    ((Finset.sum_le_sum fun i _ ↦ finiteIntegral_maximal hB T (f i) s u).trans_eq
      (Finset.mul_sum _ _ _).symm)

/-- The completed countable-source rows obey the same Euclidean estimate. -/
theorem rowCont_rows_maximal (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f g : I → OriginalRow ℱ μ T J) :
    (∫⁻ ω, ⨆ t ≤ T, ∑ i,
      ‖rowCont hB T (f i) t ω - rowCont hB T (g i) t ω‖ₑ ^ 2 ∂μ)
      ≤ 4 * ∑ i, ENNReal.ofReal (‖f i - g i‖ ^ 2) := by
  have hm : ∀ i t, Measurable fun ω ↦
      rowCont hB T (f i) t ω - rowCont hB T (g i) t ω := fun i t ↦
    (((rowCont_martingale hB T (f i)).stronglyAdapted t).mono (ℱ.le t)).measurable.sub
      (((rowCont_martingale hB T (g i)).stronglyAdapted t).mono (ℱ.le t)).measurable
  have hc : ∀ i, ∀ᵐ ω ∂μ, Continuous fun t ↦
      rowCont hB T (f i) t ω - rowCont hB T (g i) t ω := by
    intro i
    filter_upwards [rowCont_continuous hB T (f i), rowCont_continuous hB T (g i)]
      with ω hf hg
    exact hf.sub hg
  exact (lintegral_iSup_sum_sq_le hm hc T).trans
    ((Finset.sum_le_sum fun i _ ↦ rowCont_maximal_sub hB T (f i) (g i)).trans_eq
      (Finset.mul_sum _ _ _).symm)

/-- Finite partial sums converge in the Euclidean S² norm for the whole
finite state vector, using one source set for every row. -/
theorem rowCont_rows_finiteSums_S2 (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) :
    Tendsto (fun s : Finset J ↦ ∫⁻ ω, ⨆ t ≤ T, ∑ i,
      ‖rowCont hB T (f i) t ω - finiteIntegral B T (f i) s t ω‖ₑ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun s : Finset J ↦ ∑ i, ∫⁻ ω,
      (⨆ t ≤ T, ‖rowCont hB T (f i) t ω - finiteIntegral B T (f i) s t ω‖ₑ) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ ↦ rowCont_finiteSums_S2 hB T (f i))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun s ↦ ?_
  have hm : ∀ i t, Measurable fun ω ↦
      rowCont hB T (f i) t ω - finiteIntegral B T (f i) s t ω := fun i t ↦
    (((rowCont_martingale hB T (f i)).stronglyAdapted t).mono (ℱ.le t)).measurable.sub
      (((finiteIntegral_martingale hB T (f i) s).stronglyAdapted t).mono
        (ℱ.le t)).measurable
  have hc : ∀ i, ∀ᵐ ω ∂μ, Continuous fun t ↦
      rowCont hB T (f i) t ω - finiteIntegral B T (f i) s t ω := by
    intro i
    filter_upwards [rowCont_continuous hB T (f i),
      finiteIntegral_continuous hB T (f i) s] with ω hf hs
    exact hf.sub hs
  exact lintegral_iSup_sum_sq_le hm hc T

omit [Fintype I] in
/-- All countably many state rows have continuous paths on one event. -/
theorem rowCont_rows_continuous [Countable I] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ i, Continuous fun t ↦ rowCont hB T (f i) t ω :=
  ae_all_iff.mpr fun i ↦ rowCont_continuous hB T (f i)

end
end MindFormal.GroupsWorld
