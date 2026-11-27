import MindFormal.Tools.ReflectedOU.Consequences
set_option linter.style.header false

/-!
The scalar comparison part of the delay-uniform awareness floor (G16).
This module proves an endpoint bound, hence a passage bound, from the
primitive reflected integral equation. It does not assert that an arbitrary
predictable constant-norm stochastic row is Brownian. That identification
must be proved separately before applying this result to that scope.
-/

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Takes an arbitrary nonnegative reflected path with integrable drift
`nu * (target - x)`, a nonnegative target on the horizon, and its continuous
additive driver. Provides a pathwise lower comparison by the constructed
zero-start, zero-target reflected OU path, for every time including zero.
No independence of the target or entering state is needed. A consumer
instantiates `hx` with the actual scalar equation and `htarget` with the
native target bound; the regulator remains the physical activity floor. -/
theorem zero_target_le {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (x w : C(HorizonTime H, ℝ)) (target : ℝ → ℝ)
    (hx : ScalarDynamics hH x w
      (fun s ↦ ν * (target s - x.IccExtend hH s)))
    (htarget : ∀ s : HorizonTime H, 0 ≤ target s)
    (t : HorizonTime H) :
    scalarOU hH ν 0 0 w t ≤ x t := by
  apply scalar_same_innovation_order hH _ x w _ _
    (scalarOU_dynamics hH ν 0 (le_refl 0) w) hx t
  · rw [scalarOU_initial hH ν 0 (le_refl 0)]
    exact hx.nonnegative _
  · intro s _ hs
    apply mul_le_mul_of_nonneg_left _ ν.coe_nonneg
    change 0 - Set.IccExtend hH (scalarOU hH ν 0 0 w) s ≤
      target s - Set.IccExtend hH x s
    rw [Set.IccExtend_val, Set.IccExtend_val]
    linarith [htarget s]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}

/-- Takes a filtered scalar Brownian source and a continuous measurable
version agreeing at every time on one common full-measure event. Also takes
the actual reflected scalar integral equation at positive rate, loading and
horizon, with any random nonnegative initial value and any nonnegative
integrable target. Provides the explicit positive Gaussian endpoint lower
bound. The equation and target assumptions need hold only almost surely.
The bound depends only on rate, loading, horizon and level, so the same bound
applies across all delays or preparation laws satisfying these hypotheses.
Consumers must establish the Brownian representation of their original row;
neither a passage law nor the desired probability bound is an input. -/
theorem awareness_endpoint_floor (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω)
    {H : ℝ≥0} (hH : 0 < H) {α : ℝ} (hα : 0 < α)
    (x : Ω → C(HorizonTime (H : ℝ), ℝ)) (target : Ω → ℝ → ℝ)
    (hx : ∀ᵐ ω ∂μ, ScalarDynamics H.coe_nonneg (x ω)
      (ReflectedOU.loadedPath G hc H ω)
      (fun s ↦ ν * (target ω s - (x ω).IccExtend H.coe_nonneg s)))
    (htarget : ∀ᵐ ω ∂μ, ∀ s : HorizonTime (H : ℝ), 0 ≤ target ω s) :
    0 < ReflectedOU.erfc (α / (Real.sqrt 2 * ReflectedOU.chi ν G H)) ∧
    ReflectedOU.erfc (α / (Real.sqrt 2 * ReflectedOU.chi ν G H)) ≤
      μ.real {ω | α ≤ x ω ⟨H, H.coe_nonneg, le_rfl⟩} := by
  refine ⟨ReflectedOU.erfc_pos _, ?_⟩
  have hlaw := ReflectedOU.endpoint_consequences hB hν hG hc hm he hH hα
  rw [← hlaw.2.2.1]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hx, htarget] with ω hω htω
  intro hωα
  exact hωα.trans (zero_target_le H.coe_nonneg ν (x ω)
    (ReflectedOU.loadedPath G hc H ω) (target ω) hω htω _)

/-- The endpoint floor also bounds the event of reaching awareness at any
time in the closed probe horizon. This includes awareness at entry and at
the terminal endpoint. No tie-breaking or first-act rule is substituted for
this awareness event. Instantiate with the same data as
`awareness_endpoint_floor`; all initial states and target paths are allowed
subject to its primitive equation and nonnegative target hypotheses. -/
theorem awareness_passage_floor (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ≥0} (hν : 0 < ν) {G : ℝ} (hG : 0 < G)
    (hc : ∀ ω, Continuous (fun t ↦ W t ω)) (hm : ∀ t, Measurable (W t))
    (he : ∀ᵐ ω ∂μ, ∀ t, W t ω = B () t ω)
    {H : ℝ≥0} (hH : 0 < H) {α : ℝ} (hα : 0 < α)
    (x : Ω → C(HorizonTime (H : ℝ), ℝ)) (target : Ω → ℝ → ℝ)
    (hx : ∀ᵐ ω ∂μ, ScalarDynamics H.coe_nonneg (x ω)
      (ReflectedOU.loadedPath G hc H ω)
      (fun s ↦ ν * (target ω s - (x ω).IccExtend H.coe_nonneg s)))
    (htarget : ∀ᵐ ω ∂μ, ∀ s : HorizonTime (H : ℝ), 0 ≤ target ω s) :
    0 < ReflectedOU.erfc (α / (Real.sqrt 2 * ReflectedOU.chi ν G H)) ∧
    ReflectedOU.erfc (α / (Real.sqrt 2 * ReflectedOU.chi ν G H)) ≤
      μ.real {ω | ∃ t : HorizonTime (H : ℝ), α ≤ x ω t} := by
  obtain ⟨hpos, hle⟩ := awareness_endpoint_floor hB hν hG hc hm he hH hα
    x target hx htarget
  exact ⟨hpos, hle.trans (measureReal_mono (fun ω hω ↦ ⟨_, hω⟩))⟩

end
end MindFormal.A699Shared
