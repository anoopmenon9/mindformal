import MindFormal.Tools.A617Judgment.EpisodeObservableLeft
import MindFormal.Tools.A617Judgment.EpisodeCountEnvelope
import MindFormal.Tools.A617Judgment.EpisodeMartingaleLimit
import MindFormal.Tools.A617Judgment.EpisodeEulerIsometry
set_option linter.style.header false

/-! The compensated polynomial process of the constructed episode clock
is a genuine martingale. Both the process and its second-moment bound are
obtained from finite adapted Poisson sums. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open LevyStochCalc.Poisson
open scoped Topology NNReal ENNReal
universe u

/-- Primitive corrector, filter rates and finite-window choices. -/
structure Corrector (I : Type u) where
  p : Quadratic I
  ν : ℝ
  rate : ℝ
  A : ℝ
  ν_pos : 0 < ν
  rate_pos : 0 < rate
  A_nonneg : 0 ≤ A
  K : ℕ
  H : ℝ
  H_pos : 0 < H
  H_lt_K : H < K
  initial : I

namespace Corrector
variable {I : Type u} [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I]

def B (c : Corrector I) : ℝ := 2*c.p.bound c.A

omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [TopologicalSpace I] [DiscreteTopology I] in
theorem B_nonneg (c : Corrector I) : 0 ≤ c.B :=
  mul_nonneg (by norm_num) (c.p.bound_nonneg c.A_nonneg)

def coefficient (c : Corrector I) (mark : I → I) : Space (I → I) → ℝ → ℝ :=
  jumpObservable c.p c.ν c.rate c.A c.K c.H c.initial mark

omit [DecidableEq I] [TopologicalSpace I] [DiscreteTopology I] in
theorem coefficient_bound (c : Corrector I) (mark : I → I)
    (ω : Space (I → I)) (t : ℝ) : |c.coefficient mark ω t| ≤ c.B :=
  jumpObservable_bound c.p c.ν_pos c.rate_pos c.A_nonneg c.K c.H c.initial mark ω t

omit [DecidableEq I] in
theorem coefficient_adapted (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (mark : I → I) (t : ℝ) :
    Measurable[filtration q ρ t] (fun ω ↦ c.coefficient mark ω t) := by
  have hp := jumpObservable_progressive q ρ c.H_pos c.H_lt_K
    c.initial c.p c.ν c.rate c.A mark
  exact (hp.stronglyMeasurable_eval t).measurable

def approximation (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    (n : ℕ) (t : ℝ) (ω : Space (I → I)) : ℝ :=
  Euler.integral (randomMeasure.{u,0} q ρ) (filtration q ρ) c.coefficient c.B
    c.coefficient_bound (c.coefficient_adapted q ρ) c.H_pos (Nat.succ_pos n) t ω

def leftIntegrand (c : Corrector I) (ω : Space (I → I)) : ℝ × (I → I) → ℝ :=
  windowed c.H (fun z ↦
    leftJumpObservable c.p c.ν c.rate c.A c.K c.H c.initial z.2 ω z.1)

open Classical in
def actual (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    (t : ℝ) (ω : Space (I → I)) : ℝ :=
  if Simple ω then (∫ z, c.leftIntegrand ω z ∂(superposition ω).restrict (Euler.past t))-
    ∫ z, c.leftIntegrand ω z ∂(referenceIntensity (intensity q ρ)).restrict (Euler.past t)
  else 0

theorem approximation_martingale (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (n : ℕ) :
    Martingale (c.approximation q ρ n) (filtration q ρ) (law q ρ) :=
  Euler.integral_martingale (randomMeasure.{u,0} q ρ) (filtration q ρ) (poisson_filtration q ρ)
    c.coefficient c.B c.coefficient_bound (c.coefficient_adapted q ρ) c.H_pos (Nat.succ_pos n)

theorem approximation_tendsto (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (ω : Space (I → I)) (hω : Simple ω) (t : ℝ) :
    Tendsto (fun n ↦ c.approximation q ρ n t ω) atTop (𝓝 (c.actual q ρ t ω)) := by
  classical
  let : IsFiniteMeasure (((randomMeasure.{u,0} q ρ).N ω).restrict (Euler.past t)) := by
    change IsFiniteMeasure ((superposition ω).restrict (Euler.past t))
    exact finite_window ω hω.1 t
  rw [actual,ite_eq_left hω]
  exact Euler.integral_tendsto (randomMeasure.{u,0} q ρ) (filtration q ρ) c.coefficient
    c.B c.B_nonneg c.coefficient_bound (c.coefficient_adapted q ρ) c.H_pos t ω
    (fun z ↦ leftJumpObservable c.p c.ν c.rate c.A c.K c.H c.initial z.2 ω z.1)
    (fun z _ ↦ jumpObservable_tendsto_left c.p c.ν c.rate c.A c.K c.H c.initial z.2 ω z.1)

omit [DecidableEq I] in
theorem actual_adapted (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (t : ℝ) :
    Measurable[filtration q ρ t] (c.actual q ρ t) := by
  classical
  let E : ℕ → Space (I → I) → ℝ := fun n ω ↦
    if Simple ω then c.approximation q ρ n t ω else 0
  have hm : ∀ n, Measurable[filtration q ρ t] (E n) := fun n ↦
    Measurable.piecewise (simple_past q ρ t)
      ((c.approximation_martingale q ρ n).stronglyAdapted t).measurable measurable_const
  have hl : ∀ ω, Tendsto (fun n ↦ E n ω) atTop (𝓝 (c.actual q ρ t ω)) := by
    intro ω
    by_cases hω : Simple ω
    · simpa only [E,ite_eq_left hω] using c.approximation_tendsto q ρ ω hω t
    · simpa only [E,actual,ite_eq_right hω] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  exact @measurable_of_tendsto_metrizable (Space (I → I)) ℝ (filtration q ρ t)
    _ _ _ _ _ _ hm (tendsto_pi_nhds.mpr hl)

theorem approximation_ae_bound (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] (n : ℕ) (t : ℝ) :
    ∀ᵐ ω ∂law q ρ, ‖c.approximation q ρ n t ω‖ ≤
      Euler.envelope (randomMeasure.{u,0} q ρ) c.B t ω := by
  filter_upwards [simple_ae q ρ] with ω hω
  let : IsFiniteMeasure (((randomMeasure.{u,0} q ρ).N ω).restrict (Euler.past t)) := by
    change IsFiniteMeasure ((superposition ω).restrict (Euler.past t))
    exact finite_window ω hω.1 t
  exact Euler.integral_bound (randomMeasure.{u,0} q ρ) (filtration q ρ) c.coefficient c.B
    c.B_nonneg c.coefficient_bound (c.coefficient_adapted q ρ) c.H_pos (Nat.succ_pos n) t ω

omit [DecidableEq I] in
theorem actual_martingale (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] :
    Martingale (c.actual q ρ) (filtration q ρ) (law q ρ) := by
  classical
  apply martingale_dominated_limit (c.approximation q ρ) (c.actual q ρ)
    (c.approximation_martingale q ρ) (fun t ↦ (c.actual_adapted q ρ t).stronglyMeasurable)
    (Euler.envelope (randomMeasure.{u,0} q ρ) c.B)
    (Euler.envelope_integrable (randomMeasure.{u,0} q ρ) c.B)
    (c.approximation_ae_bound q ρ)
  intro t
  exact (simple_ae q ρ).mono fun ω hω ↦ c.approximation_tendsto q ρ ω hω t

omit [DecidableEq I] in
theorem actual_second_moment_le (c : Corrector I) (q : ℝ≥0) (ρ : Measure (I → I))
    [IsProbabilityMeasure ρ] :
    ∫ ω, (c.actual q ρ c.H ω) ^ 2 ∂law q ρ ≤ c.H*(q : ℝ)*c.B ^ 2 := by
  classical
  have hh : ∫ ω, (c.actual q ρ c.H ω) ^ 2 ∂law q ρ ≤
      c.H*(intensity q ρ univ).toReal*c.B ^ 2 := by
    apply square_moment_dominated_limit (fun n ω ↦ c.approximation q ρ n c.H ω)
      (c.actual q ρ c.H)
      (fun n ↦ ((c.approximation_martingale q ρ n).integrable c.H).aestronglyMeasurable)
      (Euler.envelope (randomMeasure.{u,0} q ρ) c.B c.H)
      (Euler.envelope_sq_integrable (randomMeasure.{u,0} q ρ) c.B c.H)
      (fun n ↦ c.approximation_ae_bound q ρ n c.H)
      ((simple_ae q ρ).mono fun ω hω ↦ c.approximation_tendsto q ρ ω hω c.H)
    intro n
    exact Euler.integral_second_moment_le (randomMeasure.{u,0} q ρ) (filtration q ρ)
      (poisson_filtration q ρ) c.coefficient c.B c.coefficient_bound
      (c.coefficient_adapted q ρ) c.H_pos (Nat.succ_pos n)
  simpa [intensity,Measure.smul_apply,smul_eq_mul] using hh

end Corrector
end
end MindFormal.A617Judgment.Episodes.Clock
