import MindFormal.Run.A891MomentSupport.CumulativeExpectation
import MindFormal.Tools.A891MomentSupport.TimeDensity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedFintypeInType false

namespace MindFormal.A891MomentSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair A630NativeMargins A672Repairs A881NativeBudgets
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (a : A) (i : Fin (N a)) (H : ℝ≥0)

theorem native_convex_moment
    (floor0 : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (noCap : (E.normal.range a).upper (.inr (.inl i)) = none) {G R : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (hR : 0 < R) :
    (∫ ω, convexQuadratic R (nativeActivity E a i H ω) ∂μ) ≤
      Real.exp (-(E.observed.member a).activity.ν * H) *
        (∫ ω, convexQuadratic R (nativeActivity E a i 0 ω) ∂μ) +
        ((1-(E.observed.member a).activity.g)^2+G^2/(E.observed.member a).activity.ν) *
          (1-Real.exp (-(E.observed.member a).activity.ν * H)) := by
  let m := fun t ↦ ∫ ω, convexQuadratic R (nativeActivity E a i t ω) ∂μ
  let q := fun t ↦ ∫ ω, convexGenerator E a i H bound R (t,ω) ∂μ
  let ν := (E.observed.member a).activity.ν
  let c := 1-(E.observed.member a).activity.g
  have hν : 0 < ν := (E.observed.member a).activity.ν_pos
  have hq : IntegrableOn q (Ioc 0 H) timeMeasure :=
    (convexGenerator_integrable E a i H initial bound hR).integral_prod_left
  have hm : ∀ t ≤ H, m t = m 0 + ∫ s in Ioc 0 t, q s ∂timeMeasure :=
    native_convex_expected_ito E a i H floor0 noCap initial bound hR
  have hd : ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), q t ≤ (ν*c^2+G^2)-ν*m t := by
    filter_upwards [native_expected_generator_bound E a i H initial bound hR] with t ht
    dsimp only [q,m,ν,c]
    nlinarith
  have hh := negative_gronwall_nnreal H hν m q hq hm hd
  have hc : (ν*c^2+G^2)/ν = c^2+G^2/ν := by field_simp
  simpa only [hc,m,ν,c] using hh

/-- Dominated random-start passage for the bounded-gradient convex tests.
The domination is by the actual L² state, not a deterministic start bound. -/
theorem convex_expectation_tendsto {G : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (t : ℝ≥0) (ht : t ≤ H) :
    Tendsto (fun R : ℝ ↦ ∫ ω, convexQuadratic R (nativeActivity E a i t ω) ∂μ)
      atTop (𝓝 (∫ ω, (nativeActivity E a i t ω)^2 ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ (nativeActivity E a i t ω)^2)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact (convexActivity_integrable E a i H initial bound hR t ht).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (convex_bounds hR _).1]
      exact (convex_bounds hR _).2
  · exact (native_random_l2 E a i H initial bound t ht).integrable_sq
  · exact .of_forall fun ω ↦ convex_tendsto _

/-- Sharp native activity second moment on the SAME complete experiment,
with a random L² start and bounded changing original innovation row.
Window exhaustion, zero floor, genuine martingale mean, expectation,
negative Grönwall and dominated passage are all derived internally. -/
theorem native_random_moment
    (floor0 : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (noCap : (E.normal.range a).upper (.inr (.inl i)) = none) {G : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2) :
    (∫ ω, (nativeActivity E a i H ω)^2 ∂μ) ≤
      Real.exp (-(E.observed.member a).activity.ν * H) *
        (∫ ω, (nativeActivity E a i 0 ω)^2 ∂μ) +
        ((1-(E.observed.member a).activity.g)^2+G^2/(E.observed.member a).activity.ν) *
          (1-Real.exp (-(E.observed.member a).activity.ν * H)) := by
  have ht := convex_expectation_tendsto E a i H initial bound H le_rfl
  have h0 := convex_expectation_tendsto E a i H initial bound 0 bot_le
  apply le_of_tendsto_of_tendsto ht
    ((h0.const_mul _).add_const _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact native_convex_moment E a i H floor0 noCap initial bound hR

end
end MindFormal.A891MomentSupport
