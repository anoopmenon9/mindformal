import MindFormal.Run.A630NativeMargins.MeanIntegral
import MindFormal.Chapters.Ch02.NativeTargetConvolution
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A674GeneralNoise
open scoped NNReal Topology BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- RP3 on the actual complete run, centered from its bounded original
activity row. The ordinary zero-floor push is retained. -/
theorem centered_mean_convolution (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    meanActivity E a i H = expConv (E.observed.member a).activity.ν x₀
      (meanTarget E a i) H +
        rpDecayingVariation (E.observed.member a).activity.ν (meanPush E a i) H := by
  have he := rp_damped_convolution (E.observed.member a).activity.ν_pos H.coe_nonneg
    (meanActivity E a i) (meanPush E a i) (meanTarget E a i)
    (meanActivity_continuousOn E a i H initial bound)
    (meanPush_continuousOn E floor a i H initial bound)
    (meanPush_zero E floor a i) (meanTarget_integrable E a i H)
    (by
      intro t ht
      rw [meanActivity_zero E a i initial]
      exact mean_integral_equation E a i H initial bound t ht)
  rwa [meanActivity_zero E a i initial] at he

/-- RP3's centered actual-mean identity on a finite horizon. Initial
information fixes the starting activity, the globally bounded original
activity loading derives the true zero mean of its deterministic-kernel
integral, and FloorOnly retains the minimal physical zero-floor push.
The integrable comparison target is deterministic; the actual target
retains both writers, all values, traces, input and native focus. No
conditioning on future floor contact is used. Supplied steps: none. -/
@[clause "02.20" 7]
theorem result_02_20_7_centered_L636 (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (referenceTarget : ℝ → ℝ) (hr : IntervalIntegrable referenceTarget volume 0 H) :
    meanActivity E a i H - expConv (E.observed.member a).activity.ν x₀ referenceTarget H =
      (E.observed.member a).activity.ν *
        (∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-(E.observed.member a).activity.ν *
          ((H : ℝ) - s)) * (meanTarget E a i s - referenceTarget s)) +
        rpDecayingVariation (E.observed.member a).activity.ν (meanPush E a i) H ∧
      (∫ ω, dampedInnovation (E.observed.member a).activity.ν H
        (activityInnovation E a i) ω ∂μ) = 0 := by
  refine ⟨?_, (activity_damped_mean_zero E a i H bound).2⟩
  rw [centered_mean_convolution E floor a i H initial bound, expConv_eq, expConv_eq]
  have hm := (meanTarget_integrable E a i H).continuousOn_mul
    (show ContinuousOn (fun s : ℝ ↦ Real.exp (-(E.observed.member a).activity.ν *
      ((H : ℝ) - s))) (uIcc 0 H) from (by fun_prop))
  have hri := hr.continuousOn_mul
    (show ContinuousOn (fun s : ℝ ↦ Real.exp (-(E.observed.member a).activity.ν *
      ((H : ℝ) - s))) (uIcc 0 H) from (by fun_prop))
  simp_rw [show ∀ s : ℝ, Real.exp (-(E.observed.member a).activity.ν *
      ((H : ℝ) - s)) * (meanTarget E a i s - referenceTarget s) =
      Real.exp (-(E.observed.member a).activity.ν * ((H : ℝ) - s)) * meanTarget E a i s -
      Real.exp (-(E.observed.member a).activity.ν * ((H : ℝ) - s)) * referenceTarget s from
        fun s ↦ mul_sub _ _ _]
  rw [intervalIntegral.integral_sub hm hri]
  ring

end
end MindFormal.A630NativeMargins
