import MindFormal.Tools.ItoRiemannStieltjes
import MindFormal.Tools.StieltjesParts
import MindFormal.Tools.StieltjesTimeIntegral
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-!
Integration by parts for a bounded adapted continuous finite-variation factor and an Itô
integral on the ground's common filtration. The loading is arbitrary in predictable `L²`;
both it and the factor may read every source. Finite variation is needed only up to the
working horizon and only almost surely.
-/

namespace MindFormal.ItoFiltration
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- **Integration by parts on the common filtration**, one coordinate of the joint integral.
The stochastic integral of `w f` is `w(T) M(T) - ∫ M dw`, where `M = ∫ f dBʲ` and the last
integral is the pathwise Stieltjes integral on `[0,T]`. No derivative of `w` or continuity of
`f` is assumed; the factor's paths have continuous finite variation almost surely. -/
theorem itoCont_mulWeight_parts [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoCont B j T (mulWeight T w hw hC f) T =ᵐ[μ] fun ω ↦
      w T ω * itoCont B j T f T ω -
        StieltjesParts.localIntegral T (fun t ↦ w t ω) (fun t ↦ itoCont B j T f t ω) := by
  have h₁ := tendstoInMeasure_riemannSum hB j T w hw hC hc f
  have h₂ : TendstoInMeasure μ (riemannSum B j T w f) atTop (fun ω ↦
      w T ω * itoCont B j T f T ω -
        StieltjesParts.localIntegral T (fun t ↦ w t ω) (fun t ↦ itoCont B j T f t ω)) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ aestronglyMeasurable_riemannSum hB j T w hw.stronglyAdapted hC f n) ?_
    filter_upwards [hc, hv, itoCont_continuous hB j T f] with ω hcω hvω hMω
    have h := StieltjesParts.tendsto_left_sums_local T (fun t ↦ w t ω)
      (fun t ↦ itoCont B j T f t ω) hvω hcω hMω.continuousOn
    simpa only [riemannSum, itoCont_zero, mul_zero, sub_zero] using h
  have hver := itoCont_version hB j T (mulWeight T w hw hC f) T
  rw [min_self] at hver
  exact hver.trans (tendstoInMeasure_ae_unique h₁ h₂)

/-- **Integration by parts for all sources together.** The factor and each loading are
predictable on the same ground filtration. The pathwise correction integrates the actual
sum of the continuous source integrals against the finite-variation factor. -/
theorem itoVecCont_mulWeight_parts [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ} (hC : ∀ t ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVecCont B T (fun j ↦ mulWeight T w hw hC (f j)) T =ᵐ[μ] fun ω ↦
      w T ω * itoVecCont B T f T ω -
        StieltjesParts.localIntegral T (fun t ↦ w t ω) (fun t ↦ itoVecCont B T f t ω) := by
  classical
  let F : ℕ → Lp ℝ 2 μ := fun n ↦ ∑ j, itoAt hB j T T (stepMul T w hw.stronglyAdapted hC n (f j))
  let N : Lp ℝ 2 μ := ∑ j, itoAt hB j T T (mulWeight T w hw hC (f j))
  have hLp : Tendsto F atTop (𝓝 N) := by
    apply tendsto_finsetSum
    intro j _
    exact ((itoAt hB j T T).continuous.tendsto _).comp (tendsto_stepMul T w hw hC hc (f j))
  have h₁ := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hLp)
  have hsum (n : ℕ) : ⇑(F n) =ᵐ[μ] fun ω ↦ ∑ k ∈ Finset.range n,
      w (MathFin.QuadraticVariationL2.unifPart T n k) ω *
        (itoVecCont B T f (MathFin.QuadraticVariationL2.unifPart T n (k + 1)) ω -
          itoVecCont B T f (MathFin.QuadraticVariationL2.unifPart T n k) ω) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦
      itoAt hB j T T (stepMul T w hw.stronglyAdapted hC n (f j))),
      ae_all_iff.mpr (fun j ↦ itoAt_stepMul hB j T w hw.stronglyAdapted hC (f j) n)]
      with ω h1 h2
    change (∑ j, itoAt hB j T T (stepMul T w hw.stronglyAdapted hC n (f j)) : Lp ℝ 2 μ) ω = _
    rw [h1]
    simp_rw [h2, riemannSum, itoVecCont, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_comm
  have h₂ : TendstoInMeasure μ (fun n ↦ ⇑(F n)) atTop (fun ω ↦
      w T ω * itoVecCont B T f T ω -
        StieltjesParts.localIntegral T (fun t ↦ w t ω) (fun t ↦ itoVecCont B T f t ω)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ Lp.aestronglyMeasurable (F n)) ?_
    filter_upwards [hc, hv, (itoVecCont_spec hB T f).1, ae_all_iff.mpr hsum]
      with ω hcω hvω hMω hsumω
    simp_rw [hsumω]
    have h := StieltjesParts.tendsto_left_sums_local T (fun t ↦ w t ω)
      (fun t ↦ itoVecCont B T f t ω) hvω hcω hMω.continuousOn
    simpa only [(itoVecCont_spec hB T f).2.1, mul_zero, sub_zero] using h
  have hver := (itoVecCont_spec hB T (fun j ↦ mulWeight T w hw hC (f j))).2.2.2 T
  simp only [min_self] at hver
  have hN : itoVecCont B T (fun j ↦ mulWeight T w hw hC (f j)) T =ᵐ[μ] N :=
    hver.trans (Lp.coeFn_fun_finsetSum Finset.univ _).symm
  exact hN.trans (tendstoInMeasure_ae_unique h₁ h₂)

/-- **Finite-horizon joint integration by parts.** Both the deterministic bound on the adapted
factor and its almost-sure continuous finite variation are required only on `[0,T]`. This
includes growing deterministic integrating factors after holding them constant past `T`. -/
theorem itoVecCont_mulWeightOn_parts [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (w : ℝ≥0 → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ w) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (hv : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ w t ω) (Set.Icc 0 T))
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVecCont B T (fun j ↦ mulWeightOn T w hw hC (f j)) T =ᵐ[μ] fun ω ↦
      w T ω * itoVecCont B T f T ω -
        StieltjesParts.localIntegral T (fun t ↦ w t ω) (fun t ↦ itoVecCont B T f t ω) := by
  have hc' : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ clampWeight T w t ω) (Set.Icc 0 T) := by
    filter_upwards [hc] with ω hω
    exact hω.comp (continuous_id.min continuous_const).continuousOn
      (fun _ _ ↦ ⟨bot_le, min_le_right _ _⟩)
  have hv' : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ clampWeight T w t ω) (Set.Icc 0 T) :=
    hv.mono fun ω hω ↦ (StieltjesParts.boundedVariation_clamp T hω).mono (Set.subset_univ _)
  have h := itoVecCont_mulWeight_parts hB T (clampWeight T w)
    (predictable_clampWeight T w hw) (abs_clampWeight_le T w hC) hc' hv' f
  filter_upwards [h] with ω hω
  have heq := StieltjesParts.localIntegral_congr T (fun t ↦ itoVecCont B T f t ω)
    (w := fun t ↦ clampWeight T w t ω) (v := fun t ↦ w t ω)
    (fun t ht ↦ by simp only [clampWeight, min_eq_left ht.2])
  rw [heq] at hω
  simpa only [mulWeightOn, clampWeight, min_self] using hω

/-- **C¹ integration by parts in the book's time-integral form**, for all sources together.
Finite variation and continuity of the factor are derived from its continuous derivative.
The stochastic loading has no path regularity assumption. -/
theorem itoVecCont_mulWeightOn_parts_of_hasDerivAt [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (w v : ℝ → Ω → ℝ)
    (hw : IsStronglyPredictable ℱ (fun t : ℝ≥0 ↦ w t)) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc 0 T, ∀ ω, |w t ω| ≤ C)
    (hv : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ v t ω) (Set.Icc 0 (T : ℝ)))
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ Set.Icc 0 (T : ℝ), HasDerivAt (fun t ↦ w t ω) (v x ω) x)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoVecCont B T (fun j ↦ mulWeightOn T (fun t ↦ w t) hw hC (f j)) T =ᵐ[μ] fun ω ↦
      w T ω * itoVecCont B T f T ω -
        ∫ x in (0 : ℝ)..(T : ℝ), itoVecCont B T f x.toNNReal ω * v x ω := by
  have hreg : ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ w t ω) (Set.Icc 0 T) ∧
      BoundedVariationOn (fun t : ℝ≥0 ↦ w t ω) (Set.Icc 0 T) := by
    filter_upwards [hv, hd] with ω hvω hdω
    exact StieltjesParts.regularity_of_hasDerivAt T (fun t ↦ w t ω) (fun t ↦ v t ω) hvω hdω
  have h := itoVecCont_mulWeightOn_parts hB T (fun t ↦ w t) hw hC
    (hreg.mono fun _ h ↦ h.1) (hreg.mono fun _ h ↦ h.2) f
  filter_upwards [h, hv, hd, (itoVecCont_spec hB T f).1] with ω hω hvω hdω hcω
  rw [hω, StieltjesParts.localIntegral_eq_intervalIntegral_of_hasDerivAt T
    (fun t ↦ w t ω) (fun t ↦ v t ω) (fun t ↦ itoVecCont B T f t ω) hvω hdω hcω.continuousOn]

end
end MindFormal.ItoFiltration
