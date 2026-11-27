import MindFormal.Tools.A699Shared.LikelihoodPrice
import MindFormal.Tools.A617Settling.ProgressiveChange
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld A617Settling
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

theorem finite_energy_bound (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K) :
    ∀ᵐ ω ∂μ, rowEnergyPath (finiteRow T f) T ω ≤ (T : ℝ) * Fintype.card J * K ^ 2 := by
  have hb : ∀ᵐ p ∂predMeasure ℱ μ T,
      rowEnergyDensity (finiteRow T f) p ≤ Fintype.card J * K ^ 2 := by
    filter_upwards [ae_all_iff.mpr hf] with p hp
    rw [rowEnergyDensity_eq, tsum_fintype]
    calc
      ∑ j, (finiteRow T f j p) ^ 2 ≤ ∑ _ : J, K ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        change (f j p) ^ 2 ≤ K ^ 2
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hK).mpr (hp j)
      _ = _ := by simp
  have hm : MeasurableSet[ℱ.predictable] {p |
      rowEnergyDensity (finiteRow T f) p ≤ Fintype.card J * K ^ 2} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_le (rowEnergyDensity_measurable _) measurable_const
  have hi := integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowEnergyDensity_integrable (finiteRow T f))
  let : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ, timeMeasure_Ioc_zero]
    exact ENNReal.coe_lt_top⟩
  filter_upwards [ae_ae_of_ae_predMeasure hm hb, hi.prod_left_ae] with ω hω hiω
  change (∫ s in Ioc 0 (min T T), rowEnergyDensity (finiteRow T f) (s, ω) ∂timeMeasure) ≤ _
  rw [min_self]
  calc
    _ ≤ ∫ _ in Ioc 0 T, (Fintype.card J : ℝ) * K ^ 2 ∂timeMeasure :=
      integral_mono_ae hiω (integrable_const _) hω
    _ = _ := by
      rw [integral_const]
      simp only [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc_zero,
        ENNReal.coe_toReal, smul_eq_mul]
      ring

omit [Fintype J] in
/-- A probability-density L1 estimate controls every measurable event on
the original ground. No continuity-set or event-boundary assumption enters. -/
theorem density_event_price {Z : Ω → ℝ} (hZ : Integrable Z μ)
    (hpos : ∀ ω, 0 ≤ Z ω) (S : Set Ω) (hS : MeasurableSet S) :
    |(μ.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))).real S - μ.real S| ≤
      ∫ ω, |Z ω - 1| ∂μ := by
  have hd : (μ.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))).real S = ∫ ω in S, Z ω ∂μ := by
    rw [Measure.real, withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal hZ.restrict (Eventually.of_forall hpos),
      ENNReal.toReal_ofReal (integral_nonneg hpos)]
  rw [hd, show μ.real S = ∫ _ in S, (1 : ℝ) ∂μ by simp,
    ← integral_sub hZ.restrict (integrable_const 1)]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono_measure μ.restrict_le_self (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hZ.sub (integrable_const 1)).abs)

theorem bounded_tilt_event_price (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ j, ∀ᵐ p ∂predMeasure ℱ μ T, |f j p| ≤ K)
    (S : Set Ω) (hS : MeasurableSet S) :
    |(boundedTilt hB T f).real S - μ.real S| ≤
      Real.sqrt (Real.exp ((T : ℝ) * Fintype.card J * K ^ 2) - 1) :=
  (density_event_price (boundedLikelihood_normalized hB T f K hK hf).1
    (fun _ ↦ (Real.exp_pos _).le) S hS).trans
    (likelihood_l1_price hB T f hK hf (finite_energy_bound T f hK hf))

/-- Bounded progressive change of measure with a uniform quantitative
event price. Takes the original finite Brownian family and any bounded
progressive drift, with its actual filtration dependence. Provides an
equivalent probability law, the joint continuous corrected Brownian paths,
their original path law, and an error at most sqrt(exp(T*card(J)*U^2)-1)
for every measurable event. This tends to zero as the horizon decreases.
Sol consumers instantiate the control from their full native drifts;
neither a native event law nor a drift-independent target is an input. -/
theorem progressive_change_with_price (hB : BrownianFiltration μ ℱ B)
    {u : ℝ≥0 → Ω → J → ℝ} (hu : Progressive ℱ u)
    (U : ℝ≥0) (hU : ∀ t ω, ‖u t ω‖ ≤ U) (T : ℝ≥0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ μ ∧ μ ≪ Q) ∧
      (∀ S : Set Ω, MeasurableSet S → |Q.real S - μ.real S| ≤
        Real.sqrt (Real.exp ((T : ℝ) * Fintype.card J * (U : ℝ) ^ 2) - 1)) ∧
      ∃ W : Ω → J → C(Icc (0 : ℝ≥0) T, ℝ),
        IdentDistrib W (sourcePaths hB T) Q μ ∧
        ∀ᵐ ω ∂μ, ∀ j t, W ω j t = B j t ω -
          ∫ s in Ioc 0 (t : ℝ≥0), u s ω j ∂timeMeasure := by
  let f := progressiveLp (μ := μ) hu U hU T
  have hf := progressiveLp_bound (μ := μ) hu U hU T
  refine ⟨boundedTilt hB T f,
    boundedTilt_isProbabilityMeasure hB T f U U.coe_nonneg hf,
    boundedTilt_equivalent hB T f,
    fun S hS ↦ bounded_tilt_event_price hB T f U.coe_nonneg hf S hS,
    boundedCorrectedPaths hB T f U U.coe_nonneg,
    bounded_corrected_paths_law hB T f U U.coe_nonneg hf, ?_⟩
  filter_upwards [boundedCorrectedSource_version hB T f U hf,
    progressiveLp_drift (μ := μ) hu U hU T] with ω hw hd j t
  change boundedCorrectedSource hB T f U j t ω = _
  rw [hw, correctedBrownian, hd j t, min_eq_left t.property.2]

end
end MindFormal.A699Shared
