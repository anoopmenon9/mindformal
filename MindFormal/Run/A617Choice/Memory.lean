import MindFormal.Run.A617Choice.Encounter
import MindFormal.Run.GivenHistoryDynamics.Trace
import MindFormal.Tools.A617Choice.Memory

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def activityPath (a : A) (i : Fin (N a)) (ω : Ω) (s : ℝ) : ℝ :=
  mindActivity (E.observed.path a s.toNNReal ω) i

theorem activityPath_continuous (a : A) (i : Fin (N a)) (ω : Ω) :
    Continuous (activityPath E a i ω) := by
  unfold activityPath mindActivity
  exact (continuous_apply _).comp ((E.observed.continuous a ω).comp (by fun_prop))

/-- D4's original zero stochastic row and zero regulator are already
proved by admission; no moment or stochastic centering premise is added. -/
theorem native_trace_solution : ∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (t : ℝ≥0),
    mindTrace (E.observed.path a t ω) i l =
      expConv ((E.observed.member a).rate l) (mindTrace (E.observed.path a 0 ω) i l)
        (activityPath E a i ω) t := by
  filter_upwards [GivenHistoryDynamics.trace_convolution E] with ω hω a i l t
  rw [expConv_eq]
  exact hω a i l t

theorem native_trace_error : ∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (t : ℝ≥0)
    (b : ℝ) (error : ℝ → ℝ), IntervalIntegrable error volume 0 (t : ℝ) →
    (∀ s ∈ Icc 0 (t : ℝ), |activityPath E a i ω s - b| ≤ error s) →
    |mindTrace (E.observed.path a t ω) i l - b| ≤
      Real.exp (-(E.observed.member a).rate l * t) *
        |mindTrace (E.observed.path a 0 ω) i l - b| +
      (E.observed.member a).rate l * ∫ s in 0..(t : ℝ),
        Real.exp (-(E.observed.member a).rate l * ((t : ℝ) - s)) * error s := by
  filter_upwards [native_trace_solution E] with ω hω a i l t b error he hb
  rw [hω a i l t]
  exact retained_trace_error ((E.admitted a).rate_positive l) t.coe_nonneg
    _ error (activityPath_continuous E a i ω) he hb

end
end MindFormal.A617Choice
