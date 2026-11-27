import MindFormal.Run.A891MomentSupport.RandomMoment
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A891MomentSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630NativeMargins
open scoped NNReal BigOperators

/-- 04.12.4, ORDER L892. P: every complete admitted native experiment on
finitely many ORIGINAL Brownian sources, every member and activity, and
every defined finite horizon H. Full II/III/D4, the full pool INCLUDING
self, both native IV/V clocks and the causal world continue on this SAME
experiment. H: this activity has only its ordinary zero floor, no upper
cap, a random square-integrable start, and its changing original activity
row has norm at most G on the horizon. No bound or cap on signed W/v,
independence from the world, deterministic initial value, stopped identity,
UI, martingale mean or supplied proof step is assumed. C: the exact sharp
decaying second-moment estimate (1). The proof constructs the global
original L² row from covering native windows, applies the bounded-gradient
C² convex tests, removes the zero Stieltjes floor term, proves the true
martingale mean, takes cumulative expectations, applies negative Grönwall,
and passes to x² with random-start dominated convergence. -/
@[clause "04.12" 4]
theorem result_04_12_4_L892
    {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
    {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (floor0 : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (noCap : (E.normal.range a).upper (.inr (.inl i)) = none) {G : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2) :
    (∫ ω, (nativeActivity E a i H ω)^2 ∂μ) ≤
      Real.exp (-(E.observed.member a).activity.ν * H) *
        (∫ ω, (nativeActivity E a i 0 ω)^2 ∂μ) +
        ((1-(E.observed.member a).activity.g)^2+G^2/(E.observed.member a).activity.ν) *
          (1-Real.exp (-(E.observed.member a).activity.ν * H)) :=
  native_random_moment E a i H floor0 noCap initial bound

end
end MindFormal.A891MomentSupport
