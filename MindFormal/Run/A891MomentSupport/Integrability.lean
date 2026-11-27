import MindFormal.Run.A891MomentSupport.Drift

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

omit [Fintype J] in
theorem activityState_joint : Measurable (Function.uncurry (activityState E a i H)) :=
  (activityState_predictable E a i H).measurable.mono
    ℱ.predictable_le_prod le_rfl

theorem globalActivityDrift_integrable {G : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2) :
    Integrable (globalActivityDrift E a i H) ((timeMeasure.restrict (Ioc 0 H)).prod μ) := by
  let : IsFiniteMeasure (timeMeasure.restrict (Ioc 0 H)) :=
    inferInstanceAs (IsFiniteMeasure (MathFin.ItoIntegralCLM.timeMeasure_T H))
  obtain ⟨he,hb⟩ := native_random_l2_domination E a i H initial bound
  let e := he.aestronglyMeasurable.mk (randomActivityEnvelope E a i H)
  have hem : Measurable e := he.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : randomActivityEnvelope E a i H =ᵐ[μ] e := he.aestronglyMeasurable.ae_eq_mk
  have hei : Integrable e μ := (he.integrable one_le_two).congr heq
  let ν := (E.observed.member a).activity.ν
  let c := 1-(E.observed.member a).activity.g
  have hm : Measurable fun z : ℝ≥0 × Ω ↦ ν*(c+‖e z.2‖) := by fun_prop
  have hp : MeasurableSet {z | ‖globalActivityDrift E a i H z‖ ≤ ν*(c+‖e z.2‖)} :=
    measurableSet_le (globalActivityDrift_measurable E a i H).norm hm
  have hprod : ∀ᵐ z ∂(timeMeasure.restrict (Ioc 0 H)).prod μ,
      ‖globalActivityDrift E a i H z‖ ≤ ν*(c+‖e z.2‖) := by
    apply (Measure.ae_prod_iff_ae_ae hp).mpr
    apply (Measure.ae_ae_comm hp).mpr
    filter_upwards [globalActivityDrift_native E a i H,hb,heq] with ω hd hb heq
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with t hd ht
    rw [hd,Real.norm_eq_abs]
    apply (activityDrift_bound E a i t ω).trans
    apply mul_le_mul_of_nonneg_left _ (E.observed.member a).activity.ν_pos.le
    apply add_le_add le_rfl
    calc
      _ ≤ e ω := by simpa only [heq] using hb t ht.2
      _ ≤ ‖e ω‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
  apply Integrable.mono' (((integrable_const c).add
    (hei.norm.comp_snd (timeMeasure.restrict (Ioc 0 H)))).const_mul ν)
    (globalActivityDrift_measurable E a i H).aestronglyMeasurable hprod

def convexGenerator {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (R : ℝ) (z : ℝ≥0 × Ω) : ℝ :=
  convexFirst R (activityState E a i H z.1 z.2) * globalActivityDrift E a i H z +
    (1/2:ℝ) * convexSecond R (activityState E a i H z.1 z.2) *
      rowEnergyDensity (activityOriginalRow E a i H bound).row z

theorem convexGenerator_measurable {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (R : ℝ) : Measurable (convexGenerator E a i H bound R) := by
  have hx := activityState_joint E a i H
  have h1 : Measurable (convexFirst R) := by unfold convexFirst; fun_prop
  have h2 : Measurable (convexSecond R) := by unfold convexSecond; fun_prop
  exact ((h1.comp hx).mul (globalActivityDrift_measurable E a i H)).add
    (((h2.comp hx).const_mul (1/2:ℝ)).mul
      ((rowEnergyDensity_measurable _).mono ℱ.predictable_le_prod le_rfl))

theorem convexGenerator_integrable {G R : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (hR : 0 < R) :
    Integrable (convexGenerator E a i H bound R)
      ((timeMeasure.restrict (Ioc 0 H)).prod μ) := by
  have hx := activityState_joint E a i H
  have h1 : Measurable (convexFirst R) := by unfold convexFirst; fun_prop
  have h2 : Measurable (convexSecond R) := by unfold convexSecond; fun_prop
  have hd := globalActivityDrift_integrable E a i H initial bound
  have hq := integrable_of_integrable_trim ℱ.predictable_le_prod
    (rowEnergyDensity_integrable (activityOriginalRow E a i H bound).row)
  apply (hd.bdd_mul (h1.comp hx).aestronglyMeasurable
    (.of_forall fun z ↦ by simpa only [Real.norm_eq_abs,Function.comp_apply,Function.uncurry] using convex_first_bound hR _)).add
  apply hq.bdd_mul (((h2.comp hx).const_mul (1/2:ℝ)).aestronglyMeasurable)
  exact .of_forall fun z ↦ by
    have hb := convex_second_bounds hR (activityState E a i H z.1 z.2)
    change |(1/2:ℝ)*convexSecond R (activityState E a i H z.1 z.2)| ≤ (1:ℝ)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hb.1)]
    linarith

theorem convexActivity_integrable {G R : ℝ}
    (initial : MemLp (nativeActivity E a i 0) 2 μ)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (hR : 0 < R) (t : ℝ≥0) (ht : t ≤ H) :
    Integrable (fun ω ↦ convexQuadratic R (nativeActivity E a i t ω)) μ := by
  have hx := native_random_l2 E a i H initial bound t ht
  apply hx.integrable_sq.mono'
    ((convex_smooth hR).continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable)
  exact .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (convex_bounds hR _).1]
    exact (convex_bounds hR _).2

/-- The exact dissipative generator bound uses the self-including native
target and the ORIGINAL changing row. All other writers and races remain live. -/
theorem convexGenerator_bound {G R : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (hR : 0 < R) :
    ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), ∀ᵐ ω ∂μ,
      convexGenerator E a i H bound R (t,ω) ≤
        (E.observed.member a).activity.ν * ((1-(E.observed.member a).activity.g)^2 -
          convexQuadratic R (nativeActivity E a i t ω)) + G^2 := by
  let ν := (E.observed.member a).activity.ν
  let c := 1-(E.observed.member a).activity.g
  have hfm : Measurable (convexQuadratic R) := (convex_smooth hR).continuous.measurable
  have hp : MeasurableSet {z | convexGenerator E a i H bound R z ≤
      ν*(c^2-convexQuadratic R (activityState E a i H z.1 z.2))+G^2} :=
    measurableSet_le (convexGenerator_measurable E a i H bound R)
      (((measurable_const.sub (hfm.comp (activityState_joint E a i H))).const_mul ν).add_const _)
  have hh : ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H), ∀ᵐ ω ∂μ,
      convexGenerator E a i H bound R (t,ω) ≤
        ν*(c^2-convexQuadratic R (activityState E a i H t ω))+G^2 := by
    apply (Measure.ae_ae_comm hp).mpr
    filter_upwards [globalActivityDrift_native E a i H,
      (activityOriginalRow E a i H bound).native,E.observed.physical] with ω hd hr hx
    filter_upwards [hd,hr,ae_restrict_mem measurableSet_Ioc] with t hd hr ht
    have htarg := assembledTarget_bounds (E.observed.member a).drift
      (E.observed.input t ω a) (E.observed.rawMode t ω a) (E.observed.path a t ω) i
    have hdis := convex_dissipation hR ((hx a t).1 i) htarg.2.le
    have hν : 0 ≤ ν := (E.observed.member a).activity.ν_pos.le
    have hb := mul_le_mul_of_nonneg_left hdis hν
    have hq : rowEnergyDensity (activityOriginalRow E a i H bound).row (t,ω) ≤ G^2 := by
      rw [rowEnergyDensity_eq,tsum_fintype]
      simpa only [hr] using bound ω t ht
    have hq0 := rowEnergyDensity_nonneg (activityOriginalRow E a i H bound).row (t,ω)
    have hs := convex_second_bounds hR (nativeActivity E a i t ω)
    have hv : (1/2:ℝ)*convexSecond R (nativeActivity E a i t ω) *
        rowEnergyDensity (activityOriginalRow E a i H bound).row (t,ω) ≤ G^2 := by
      nlinarith
    dsimp only [convexGenerator,activityState]
    rw [min_eq_left ht.2,hd]
    change convexFirst R (nativeActivity E a i t ω) *
      ((E.observed.member a).activity.ν * (_-nativeActivity E a i t ω)) + _ ≤ _
    change ν*(convexFirst R (nativeActivity E a i t ω)*(_-nativeActivity E a i t ω)) ≤
      ν*(c^2-convexQuadratic R (nativeActivity E a i t ω)) at hb
    nlinarith
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with t ht htH
  simpa only [activityState,min_eq_left htH.2] using ht

end
end MindFormal.A891MomentSupport
