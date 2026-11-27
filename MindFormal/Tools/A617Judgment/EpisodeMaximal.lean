import MindFormal.Tools.A617Judgment.EpisodeActualPath
import BrownianMotion.StochasticIntegral.DoobLp
set_option linter.style.header false

/-! The computed episode corrector pays its actual Doob second-moment
bill. No stochastic inequality or martingale conclusion is a premise. -/
namespace MindFormal.A617Judgment.Episodes.Clock.Corrector
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open LevyStochCalc.Poisson
open scoped Topology NNReal ENNReal
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I]

omit [DecidableEq I] in
theorem actual_ae_bound (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (t : ℝ) :
    ∀ᵐ ω ∂law q ρ, ‖c.actual q ρ t ω‖ ≤
      Euler.envelope (randomMeasure.{u,0} q ρ) c.B t ω := by
  classical
  filter_upwards [simple_ae q ρ] with ω hω
  apply le_of_tendsto (c.approximation_tendsto q ρ ω hω t).norm
  apply Filter.Eventually.of_forall
  intro n
  let : IsFiniteMeasure (((randomMeasure.{u,0} q ρ).N ω).restrict (Euler.past t)) := by
    change IsFiniteMeasure ((superposition ω).restrict (Euler.past t))
    exact finite_window ω hω.1 t
  exact Euler.integral_bound (randomMeasure.{u,0} q ρ) (filtration q ρ) c.coefficient c.B
    c.B_nonneg c.coefficient_bound (c.coefficient_adapted q ρ) c.H_pos (Nat.succ_pos n) t ω

omit [DecidableEq I] in
theorem actual_square_integrable (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (t : ℝ) :
    Integrable (fun ω ↦ (c.actual q ρ t ω)^2) (law q ρ) := by
  have hm := ((c.actual_martingale q ρ).stronglyAdapted t).mono ((filtration q ρ).le t)
  apply (Euler.envelope_sq_integrable (randomMeasure.{u,0} q ρ) c.B t).mono'
    (hm.pow 2).aestronglyMeasurable
  filter_upwards [c.actual_ae_bound q ρ t] with ω hω
  change |(c.actual q ρ t ω)^2| ≤ _
  simpa only [abs_pow,Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) hω 2

def maximal (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    (ω : Space (I → I)) : ℝ≥0∞ := ⨆ t ≤ c.H, ‖c.actual q ρ t ω‖ₑ

omit [DecidableEq I] in
theorem maximal_measurable (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] : Measurable (c.maximal q ρ) :=
  measurable_iSup_le_enorm (c.actual_martingale q ρ) (c.actual_rightContinuous q ρ) c.H

omit [DecidableEq I] in
theorem maximal_square_integral_le (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] :
    ∫⁻ ω, (c.maximal q ρ ω)^2 ∂law q ρ ≤
      ENNReal.ofReal (16*(q : ℝ)*(c.p.bound c.A)^2*c.H) := by
  have hd := integral_iSup_le_norm_rpow_le (c.actual_martingale q ρ) c.H
    (c.actual_rightContinuous q ρ) (by norm_num : (1 : ℝ) < 2)
  have h4 : ENNReal.ofReal (((2 : ℝ)/(2-1))^(2 : ℝ)) = 4 := by
    norm_num [Real.rpow_two]
  simp only [h4,ENNReal.rpow_two] at hd
  have he : (∫⁻ ω, ‖c.actual q ρ c.H ω‖ₑ^2 ∂law q ρ) =
      ENNReal.ofReal (∫ ω, (c.actual q ρ c.H ω)^2 ∂law q ρ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (c.actual_square_integrable q ρ c.H)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    apply lintegral_congr
    intro ω
    rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
  change (∫⁻ ω, (c.maximal q ρ ω)^2 ∂law q ρ) ≤ _ at hd
  rw [he] at hd
  calc
    (∫⁻ ω, (c.maximal q ρ ω)^2 ∂law q ρ)
      ≤ 4*ENNReal.ofReal (∫ ω, (c.actual q ρ c.H ω)^2 ∂law q ρ) := hd
    _ ≤ 4*ENNReal.ofReal (c.H*(q : ℝ)*c.B^2) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (c.actual_second_moment_le q ρ)) 4
    _ = ENNReal.ofReal (16*(q : ℝ)*(c.p.bound c.A)^2*c.H) := by
      rw [← ENNReal.ofReal_ofNat 4,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      unfold B
      ring

omit [DecidableEq I] in
theorem maximal_tail (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] {z : ℝ} (hz : 0 < z) :
    (law q ρ).real {ω | ENNReal.ofReal z < c.maximal q ρ ω} ≤
      16*(q : ℝ)*(c.p.bound c.A)^2*c.H/z^2 := by
  have hsq : 0 < z^2 := sq_pos_of_pos hz
  have hm := (c.maximal_measurable q ρ).pow_const 2
  have hk := meas_ge_le_lintegral_div (μ := law q ρ) hm.aemeasurable
    (show ENNReal.ofReal (z^2) ≠ 0 by positivity) ENNReal.ofReal_ne_top
  have hs : {ω | ENNReal.ofReal z < c.maximal q ρ ω} ⊆
      {ω | ENNReal.ofReal (z^2) ≤ (c.maximal q ρ ω)^2} := by
    intro ω hω
    change ENNReal.ofReal (z^2) ≤ _
    rw [ENNReal.ofReal_pow hz.le]
    exact pow_le_pow_left₀ zero_le hω.le 2
  have hd : law q ρ {ω | ENNReal.ofReal z < c.maximal q ρ ω} ≤
      ENNReal.ofReal (16*(q : ℝ)*(c.p.bound c.A)^2*c.H/z^2) := by
    apply (measure_mono hs).trans
    apply hk.trans
    calc
      (∫⁻ ω, (c.maximal q ρ ω)^2 ∂law q ρ)/ENNReal.ofReal (z^2)
        ≤ ENNReal.ofReal (16*(q : ℝ)*(c.p.bound c.A)^2*c.H)/ENNReal.ofReal (z^2) := by
          gcongr
          exact c.maximal_square_integral_le q ρ
      _ = _ := by rw [ENNReal.ofReal_div_of_pos hsq]
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  have hH := c.H_pos
  rwa [ENNReal.toReal_ofReal (by positivity)] at ht

end
end MindFormal.A617Judgment.Episodes.Clock.Corrector
