import MindFormal.Tools.A699Shared.OUMeanPotential
import MindFormal.Tools.A699Shared.ReflectedOriginalIto
import MindFormal.Tools.A699Shared.StoppedTimeIntegral
import MindFormal.Tools.GroupsWorld.StochasticMean
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

theorem integral_alive_time {H τ : ℝ≥0} (hτ : τ ≤ H) :
    (∫ s in Ioc 0 H, if s ≤ τ then (-1 : ℝ) else 0 ∂timeMeasure) = -(τ : ℝ) := by
  change (∫ s in Ioc 0 H, (Iic τ).indicator (fun _ ↦ (-1 : ℝ)) s ∂timeMeasure) = _
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, min_eq_right hτ, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, timeMeasure_Ioc_zero,
    ENNReal.coe_toReal, smul_eq_mul, mul_neg, mul_one]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 1000000 in
-- The original Itô row has dependent predictable and compact-bound proofs.
/-- The explicit SI5 potential evaluates a stopped OU mean. Takes only
the primitive original-row decomposition, stopped OU drift and quadratic
energy, and the minimal physical-floor push. The bounded stopped range
supplies all test and martingale integrability. Provides the finite-horizon
mean identity and bound, with no expectation or passage law assumed.
Consumers construct the stop at the actual closed-level hit. -/
theorem stopped_ou_mean_identity (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (r : OriginalRow ℱ μ H J) (ν χ T α x₀ : ℝ) (hχ : χ ≠ 0)
    (τ : Ω → ℝ≥0) (hτm : Measurable τ) (hτH : ∀ ω, τ ω ≤ H)
    (A X K : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ s, X s ω = x₀ + A s ω + rowCont hB H r s ω)
    (hA : ∀ s, Measurable (A s)) (hp : IsStronglyPredictable ℱ X)
    (hXc : ∀ ω, Continuous fun s ↦ X s ω) (hX0 : ∀ ω, X 0 ω = x₀)
    (hrange : ∀ s ω, X s ω ∈ Icc 0 α)
    (hAK : ∀ᵐ ω ∂μ, ∀ s ∈ Icc 0 H,
      A s ω = timePrimitive H (fun t ↦ if t ≤ τ ω then ν * (T - X t ω) else 0) s + K s ω)
    (hKc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ K s ω) (Icc 0 H))
    (hKm : ∀ᵐ ω ∂μ, MonotoneOn (fun s ↦ K s ω) (Icc 0 H))
    (hKf : ∀ᵐ ω ∂μ, ∀ a d : ℝ≥0, a ≤ d → d ≤ H →
      (∀ s ∈ Icc a d, 0 < X s ω) → K a ω = K d ω)
    (henergy : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Ioc 0 H),
      rowEnergyDensity r (s, ω) = if s ≤ τ ω then χ ^ 2 else 0) :
    (∫ ω, (τ ω : ℝ) ∂μ) + (∫ ω, ouMeanPotential ν χ T α (X H ω) ∂μ) =
        ouMeanPotential ν χ T α x₀ ∧
      (∫ ω, (τ ω : ℝ) ∂μ) ≤ ouMeanPotential ν χ T α x₀ := by
  let f := ouMeanPotential ν χ T α
  have hf : ContDiff ℝ 2 f := ouMeanPotential_smooth ν χ T α
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv (by norm_num)).continuousOn (s := Icc (0 : ℝ) α)
  have hgrad (s : ℝ≥0) (ω : Ω) : |deriv f (X s ω)| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC (X s ω) (hrange s ω)
  let b : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ τ ω then ν * (T - X s ω) else 0
  have hb (ω : Ω) : IntegrableOn (fun s ↦ b s ω) (Ioc 0 H) timeMeasure := by
    have hc : Continuous fun s ↦ ν * (T - X s ω) :=
      (continuous_const.sub (hXc ω)).const_mul ν
    exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iic
  have hi := reflected_original_ito_all hB H r (fun _ ↦ x₀) A X b K hX
    measurable_const hA hp hXc (Eventually.of_forall hb) hAK hKc hKm hKf
    (Eventually.of_forall fun ω s _ ↦ (hrange s ω).1) hf hgrad
  have hboundary := ouMeanPotential_boundary_generator ν χ T α hχ
  have hid : ∀ᵐ ω ∂μ, f (X H ω) - f x₀ = -(τ ω : ℝ) +
      rowCont hB H (scalarItoRow H r hp hf hgrad) H ω := by
    filter_upwards [hi,henergy] with ω hi he
    have hgen : (∫ s in Ioc 0 H, scalarItoGenerator r f X b s ω ∂timeMeasure) =
        -(τ ω : ℝ) := by
      rw [← integral_alive_time (hτH ω)]
      apply integral_congr_ae
      filter_upwards [he] with s hes
      dsimp only [scalarItoGenerator,b]
      rw [hes]
      split_ifs with hs
      · have h := hboundary.2.2 (X s ω)
        dsimp only [f] at *
        nlinarith
      · ring
    have h := hi H le_rfl
    rw [hgen,hX0 ω,hboundary.1,zero_mul,add_zero] at h
    exact h
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
    (s := Icc (0 : ℝ) α)
  have hfm : Measurable (fun ω ↦ f (X H ω)) :=
    hf.continuous.measurable.comp ((hp.stronglyAdapted H).mono (ℱ.le H)).measurable
  have hfi : Integrable (fun ω ↦ f (X H ω)) μ :=
    (integrable_const D).mono' hfm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hD _ (hrange H ω))
  have hτi : Integrable (fun ω ↦ (τ ω : ℝ)) μ :=
    (integrable_const (H : ℝ)).mono'
      (NNReal.continuous_coe.measurable.comp hτm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (τ ω).coe_nonneg]
        exact_mod_cast hτH ω)
  have he := integral_congr_ae hid
  rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_add (f := fun ω ↦ -(τ ω : ℝ))
      (g := fun ω ↦ rowCont hB H (scalarItoRow H r hp hf hgrad) H ω) hτi.neg
      ((rowCont_martingale hB H _).integrable H), integral_neg,
    rowCont_integral_zero, add_zero] at he
  have hn : 0 ≤ ∫ ω, f (X H ω) ∂μ := integral_nonneg fun ω ↦
    ouMeanPotential_nonneg ν χ T α _ (hrange H ω).1 (hrange H ω).2
  exact ⟨by linarith, by linarith⟩

end
end MindFormal.A699Shared
