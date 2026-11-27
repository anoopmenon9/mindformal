import MindFormal.Tools.ScalarExit.Localization
import MindFormal.Tools.ScalarExit.PrefixRiemann
import MindFormal.Tools.ScalarExit.Drift
import MindFormal.Tools.PredictableVersion
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration MathFin.AdaptedDrift

/-- The finite cap and the existing stopped process read exactly the same time. -/
theorem stopped_eq_cap {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (L : ℝ) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess X (levelHit (fun t ω ↦ |X t ω|) L) t ω =
      X (cappedLevelHit (fun t ω ↦ |X t ω|) L t ω) ω := by
  unfold stoppedProcess cappedLevelHit
  induction levelHit (fun t ω ↦ |X t ω|) L ω using WithTop.recTopCoe with
  | top => rw [min_top_left,min_top_right]; rfl
  | coe r =>
    rw [← WithTop.coe_min,← WithTop.coe_min]
    change X (min t r) ω = X (min r t) ω
    rw [min_comm]

/-- The stopped OU drift is uniformly bounded; its source state is never
replaced by a mean or by a new stochastic process. -/
theorem stopped_drift_bound {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t ↦ X t ω) {ν d L : ℝ} (hν : 0 ≤ ν)
    (h0 : ∀ ω, |X 0 ω| ≤ L) (t : ℝ≥0) (ω : Ω) :
    |ν*(d-stoppedProcess X (levelHit (fun t ω ↦ |X t ω|) L) t ω)| ≤ ν*(|d|+L) := by
  rw [abs_mul,abs_of_nonneg hν]
  apply mul_le_mul_of_nonneg_left _ hν
  apply (abs_sub _ _).trans
  rw [stopped_eq_cap]
  exact add_le_add_right (stopped_abs_bound X hc h0 t ω) _

/-- Localizing the drift changes no path before its original exit. -/
theorem localized_path_agrees {Ω J : Type*} (B : J → ℝ≥0 → Ω → ℝ) (j : J)
    (X : ℝ≥0 → Ω → ℝ) (ν d L x₀ σ : ℝ)
    (equation : ∀ t ω, X t ω = x₀+MathFin.AdaptedDrift.driftPath (fun t ω ↦ ν*(d-X t ω)) t ω+σ*B j t ω)
    (t : ℝ≥0) (ω : Ω) (ht : (t:WithTop ℝ≥0) ≤ levelHit (fun t ω ↦ |X t ω|) L ω) :
    x₀+MathFin.AdaptedDrift.driftPath (fun t ω ↦ ν*(d-stoppedProcess X (levelHit (fun t ω ↦ |X t ω|) L) t ω)) t ω+
      σ*B j t ω = X t ω := by
  rw [equation t ω]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [stoppedProcess_eq_of_le (show (s:WithTop ℝ≥0) ≤ levelHit (fun t ω ↦ |X t ω|) L ω from
    (WithTop.coe_le_coe.mpr hs.2).trans ht)]

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The stopped scalar integral has mean zero by the proved cut-integrand
identity. This does not require an unbounded optional-stopping assertion. -/
theorem integral_stopped_zero (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, stoppedProcess (itoCont B j T f) τ t ω ∂μ = 0 := by
  rw [← integral_congr_ae (itoCont_stopSet hB j T f hτ t)]
  have h := (scalar_integral_martingale hB j T (restrictPred (stopSet τ) (measurableSet_stopSet hτ) f)).setIntegral_eq
    (show (0:ℝ≥0) ≤ t from zero_le) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  rw [← h]
  simp only [itoCont_zero,integral_zero]

end
end MindFormal.ScalarExit
