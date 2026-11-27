import MindFormal.Run.A891MomentSupport.Integrability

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

/-- The cumulative expected Itô identity is derived from the actual native
equations and the genuine original L² martingale, for random L² starts.
No expected identity, stopped mean, UI or success event is supplied. -/
theorem native_convex_expected_ito
    (floor0 : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (noCap : (E.normal.range a).upper (.inr (.inl i)) = none) {G R : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (hR : 0 < R) (t : ℝ≥0) (ht : t ≤ H) :
    (∫ ω, convexQuadratic R (nativeActivity E a i t ω) ∂μ) =
      (∫ ω, convexQuadratic R (nativeActivity E a i 0 ω) ∂μ) +
        ∫ s in Ioc 0 t, (∫ ω, convexGenerator E a i H bound R (s,ω) ∂μ) ∂timeMeasure := by
  obtain ⟨M,hM,hmean,hi⟩ := native_convex_ito_all E a i H floor0 noCap bound hR
  have hg := convexGenerator_integrable E a i H initial bound hR
  have hgt : Integrable (convexGenerator E a i H bound R)
      ((timeMeasure.restrict (Ioc 0 t)).prod μ) := hg.mono_measure
    (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht) le_rfl) le_rfl)
  have h0 := convexActivity_integrable E a i H initial bound hR 0 bot_le
  have hx := convexActivity_integrable E a i H initial bound hR t ht
  have he : (fun ω ↦ convexQuadratic R (nativeActivity E a i t ω) -
      convexQuadratic R (nativeActivity E a i 0 ω)) =ᵐ[μ]
      fun ω ↦ (∫ s in Ioc 0 t, convexGenerator E a i H bound R (s,ω) ∂timeMeasure)+M t ω := by
    filter_upwards [hi,globalActivityDrift_native E a i H] with ω hi hd
    rw [hi t ht]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht) hd,
      ae_restrict_mem measurableSet_Ioc] with s hs hsT
    dsimp only [convexGenerator,activityState]
    rw [min_eq_left (hsT.2.trans ht),hs]
  have h := integral_congr_ae he
  rw [integral_sub hx h0,integral_add hgt.integral_prod_right
    ((hM t).integrable one_le_two),hmean t,add_zero] at h
  have hswap := integral_integral_swap
    (f := fun s ω ↦ convexGenerator E a i H bound R (s,ω)) hgt
  change (∫ s in Ioc 0 t, ∫ ω, convexGenerator E a i H bound R (s,ω) ∂μ ∂timeMeasure) =
    ∫ ω, ∫ s in Ioc 0 t, convexGenerator E a i H bound R (s,ω) ∂timeMeasure ∂μ at hswap
  rw [← hswap] at h
  linarith

theorem native_expected_generator_bound {G R : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (hR : 0 < R) :
    ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      (∫ ω, convexGenerator E a i H bound R (t,ω) ∂μ) ≤
        (E.observed.member a).activity.ν * ((1-(E.observed.member a).activity.g)^2 -
          (∫ ω, convexQuadratic R (nativeActivity E a i t ω) ∂μ)) + G^2 := by
  have hg := convexGenerator_integrable E a i H initial bound hR
  filter_upwards [hg.prod_right_ae,convexGenerator_bound E a i H bound hR,
    ae_restrict_mem measurableSet_Ioc] with t hg hb ht
  have hx := convexActivity_integrable E a i H initial bound hR t ht.2
  have hu := (((integrable_const ((1-(E.observed.member a).activity.g)^2)).sub hx).const_mul
    (E.observed.member a).activity.ν).add (integrable_const (G^2))
  have hi := integral_mono_ae hg hu hb
  change (∫ ω, convexGenerator E a i H bound R (t,ω) ∂μ) ≤
    ∫ ω, (E.observed.member a).activity.ν * ((1-(E.observed.member a).activity.g)^2 -
      convexQuadratic R (nativeActivity E a i t ω)) + G^2 ∂μ at hi
  have hs : Integrable (fun ω ↦ (1-(E.observed.member a).activity.g)^2 -
      convexQuadratic R (nativeActivity E a i t ω)) μ := (integrable_const _).sub hx
  have hc : Integrable (fun ω ↦ (E.observed.member a).activity.ν *
      ((1-(E.observed.member a).activity.g)^2 -
        convexQuadratic R (nativeActivity E a i t ω))) μ := hs.const_mul _
  rw [integral_add hc (integrable_const _),integral_const_mul,
    integral_sub (integrable_const _) hx] at hi
  simpa using hi

end
end MindFormal.A891MomentSupport
