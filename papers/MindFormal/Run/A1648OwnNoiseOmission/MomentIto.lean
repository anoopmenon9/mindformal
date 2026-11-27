/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1648OwnNoiseOmission.MomentWindow

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1648OwnNoiseOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration A699Shared A891MomentSupport
open A1029AttentionTiming A695LearningValue CompanionBounds DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open A1625LongOmission (activityLoading)
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : NativeRun (N := N) (n := n) (T := T) (Λ := Λ) hB} {G : Fin N → ℝ}
  (C : ActivityNoise E G)

private abbrev actOrig (i : Fin N) (H : ℝ≥0) : OriginalRow ℱ μ H (Fin N) :=
  constantOriginalRow H (activityLoading G i)

private theorem convex_grad (i : Fin N) {R : ℝ} (hR : 0 < R) (s : ℝ≥0) (ω : Ω) :
    |deriv (convexQuadratic R) (act E i s ω)| ≤ 2 * R := by
  rw [deriv_convex hR]
  exact convex_first_bound hR _

/-- The finite-variation part left after the drift on the same horizon. -/
private def actPush (i : Fin N) (H : ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ :=
  act E i s ω - act E i 0 ω -
    rowCont C.brownian H (actOrig (ℱ := ℱ) (μ := μ) (G := G) i H) s ω -
    timePrimitive H (fun t ↦ actDrift E i t ω) s

private theorem actPush_eq (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ s ≤ H,
      actPush C i H s ω = E.observed.push () s ω (.inr (.inl i)) := by
  filter_upwards [activity_integral C i H] with ω hd s hs
  have he := act_equation C i s ω
  have htp : timePrimitive H (fun t ↦ actDrift E i t ω) s =
      ∫ t in Ioc 0 s, actDrift E i t ω ∂timeMeasure := by
    exact congrArg (fun u ↦ ∫ t in Ioc 0 u, actDrift E i t ω ∂timeMeasure) (min_eq_left hs)
  unfold actPush
  rw [htp, ← hd s hs]
  linarith

private theorem actPush_regulator (floor : A674GeneralNoise.FloorOnly E) (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ actPush C i H s ω) (Icc 0 H) ∧
      MonotoneOn (fun s ↦ actPush C i H s ω) (Icc 0 H) ∧
      ∀ a d : ℝ≥0, a ≤ d → d ≤ H → (∀ s ∈ Icc a d, 0 < act E i s ω) →
        actPush C i H a ω = actPush C i H d ω := by
  filter_upwards [actPush_eq C i H, act_floor floor i] with ω hp hK
  refine ⟨hK.2.1.continuousOn.congr (fun s hs ↦ hp s hs.2), ?_, ?_⟩
  · intro a ha b hb hab
    change actPush C i H a ω ≤ actPush C i H b ω
    rw [hp a ha.2, hp b hb.2]
    exact hK.2.2.1 hab
  · intro a d had hd hpos
    rw [hp a (had.trans hd), hp d hd]
    exact hK.2.2.2 a d had hpos

/-- The martingale term of the convex test's Itô expansion. -/
def actMart (i : Fin N) (H : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    ℝ≥0 → Ω → ℝ :=
  rowCont C.brownian H (scalarItoRow H (constantOriginalRow H (activityLoading G i))
    (act_predictable E i) (convex_smooth hR) (convex_grad (E := E) i hR))

/-- **Itô for the convex test** on one event at every time of the horizon; the floor term is
zero. -/
private theorem act_convex_ito (floor : A674GeneralNoise.FloorOnly E) (i : Fin N) (H : ℝ≥0) {R : ℝ}
    (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ∀ s ≤ H,
      convexQuadratic R (act E i s ω) - convexQuadratic R (act E i 0 ω) =
        (∫ t in Ioc 0 s, scalarItoGenerator (actOrig (ℱ := ℱ) (μ := μ) (G := G) i H)
          (convexQuadratic R) (act E i) (actDrift E i) t ω ∂timeMeasure) +
        actMart C i H hR s ω := by
  have hreg := actPush_regulator C floor i H
  have hi := reflected_original_ito_all C.brownian H (constantOriginalRow H (activityLoading G i))
    (act E i 0) (fun s ω ↦ act E i s ω - act E i 0 ω -
      rowCont C.brownian H (constantOriginalRow H (activityLoading G i)) s ω)
    (act E i) (actDrift E i) (actPush C i H)
    (.of_forall fun ω s ↦ by ring) (act_measurable E i 0)
    (fun s ↦ ((act_measurable E i s).sub (act_measurable E i 0)).sub
      (((rowCont_adapted _ H _ s).mono (ℱ.le s)).measurable))
    (act_predictable E i) (act_continuous E i)
    (actDrift_integrable E i H)
    (.of_forall fun ω s _ ↦ by unfold actPush; ring)
    (hreg.mono fun _ h ↦ h.1) (hreg.mono fun _ h ↦ h.2.1) (hreg.mono fun _ h ↦ h.2.2)
    ((act_nonneg E).mono fun _ hn s _ ↦ hn i s) (convex_smooth hR) (convex_grad (E := E) i hR)
  filter_upwards [hi] with ω h s hs
  have he := h s hs
  rw [deriv_convex hR, convex_first_zero, zero_mul, add_zero] at he
  exact he

private theorem act_energy (G : Fin N → ℝ) (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      rowEnergyDensity (actOrig (ℱ := ℱ) (μ := μ) (G := G) i H) (t, ω) = loadNormSq (activityLoading G i) :=
  original_row_sections (constantRow_energy H (activityLoading G i))

private theorem act_generator_bound (i : Fin N) (H : ℝ≥0)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      scalarItoGenerator (actOrig (ℱ := ℱ) (μ := μ) (G := G) i H) (convexQuadratic R) (act E i)
          (actDrift E i) t ω ≤
        (member E).drift.activity.ν * ((1 - (member E).drift.activity.g) ^ 2 -
          convexQuadratic R (act E i t ω)) + loadNormSq (activityLoading G i) := by
  filter_upwards [act_energy (ℱ := ℱ) (μ := μ) G i H, act_nonneg E] with ω he hn
  filter_upwards [he] with t ht
  have hν := (member E).drift.activity.ν_pos
  have hT := (actTarget_bounds E i t ω).2.le
  have hd := convex_dissipation hR (hn i t) hT
  have h2 := convex_second_bounds hR (act E i t ω)
  have hL := loadNormSq_nonneg (activityLoading G i)
  unfold scalarItoGenerator actDrift
  rw [deriv_convex hR, deriv_convex_first hR, ht]
  change convexFirst R (act E i t ω) * ((member E).drift.activity.ν * (actTarget E i t ω - act E i t ω)) +
    1 / 2 * (convexSecond R (act E i t ω) * loadNormSq (activityLoading G i)) ≤ _
  have hm := mul_le_mul_of_nonneg_left hd hν.le
  have hs : convexSecond R (act E i t ω) * loadNormSq (activityLoading G i) ≤ 2 * loadNormSq (activityLoading G i) :=
    mul_le_mul_of_nonneg_right h2.2 hL
  nlinarith

private theorem act_generator_integrable (i : Fin N) (H : ℝ≥0)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun t ↦ scalarItoGenerator
      (actOrig (ℱ := ℱ) (μ := μ) (G := G) i H) (convexQuadratic R) (act E i) (actDrift E i) t ω)
      (Ioc 0 H) timeMeasure := by
  filter_upwards [act_energy (ℱ := ℱ) (μ := μ) G i H, actDrift_integrable E i H] with ω he hD
  have hc1 : Continuous fun t ↦ deriv (convexQuadratic R) (act E i t ω) :=
    ((convex_smooth hR).continuous_deriv (by norm_num)).comp (act_continuous E i ω)
  have hs : Continuous (convexSecond R) := by
    unfold convexSecond
    exact continuous_const.div (by fun_prop) fun x ↦ (pow_pos (root_positive hR x) 3).ne'
  have hc2 : Continuous fun t ↦ deriv (deriv (convexQuadratic R)) (act E i t ω) := by
    rw [deriv_deriv_convex hR]
    exact hs.comp (act_continuous E i ω)
  have h1 : IntegrableOn (fun t ↦ deriv (convexQuadratic R) (act E i t ω) * actDrift E i t ω)
      (Ioc 0 H) timeMeasure :=
    hD.bdd_mul hc1.aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact convex_grad (E := E) i hR t ω)
  have h2 : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * loadNormSq (activityLoading G i))) (Ioc 0 H) timeMeasure :=
    (by fun_prop : Continuous fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * loadNormSq (activityLoading G i))).integrableOn_Ioc
  have h2' : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * rowEnergyDensity (actOrig (ℱ := ℱ) (μ := μ) (G := G) i H) (t, ω))) (Ioc 0 H) timeMeasure :=
    h2.congr_fun_ae (by filter_upwards [he] with t ht; rw [ht])
  exact h1.add h2'

/-- **(12), pathwise.** Between any two times of the horizon the convex test grows by at most
its dissipative bound plus the martingale increment. -/
theorem act_convex_step (floor : A674GeneralNoise.FloorOnly E) (i : Fin N) (H : ℝ≥0) {R : ℝ}
    (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ∀ v u : ℝ≥0, v ≤ u → u ≤ H →
      convexQuadratic R (act E i u ω) - convexQuadratic R (act E i v ω) -
          (actMart C i H hR u ω - actMart C i H hR v ω) ≤
        ∫ t in Ioc v u, ((member E).drift.activity.ν * ((1 - (member E).drift.activity.g) ^ 2 -
          convexQuadratic R (act E i t ω)) + loadNormSq (activityLoading G i)) ∂timeMeasure := by
  filter_upwards [act_convex_ito C floor i H hR, act_generator_bound (E := E) (G := G) i H hR,
    act_generator_integrable (E := E) (G := G) i H hR] with ω hito hb hint v u hvu huH
  set gen := fun t ↦ scalarItoGenerator (actOrig (ℱ := ℱ) (μ := μ) (G := G) i H) (convexQuadratic R) (act E i)
    (actDrift E i) t ω
  have h0v : (0 : ℝ≥0) ≤ v := bot_le
  have hu := hito u huH
  have hv := hito v (hvu.trans huH)
  have hsplit : ∫ t in Ioc 0 u, gen t ∂timeMeasure =
      (∫ t in Ioc 0 v, gen t ∂timeMeasure) + ∫ t in Ioc v u, gen t ∂timeMeasure := by
    rw [← Ioc_union_Ioc_eq_Ioc (h0v) hvu]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc le_rfl (hvu.trans huH)))
      (hint.mono_set (Ioc_subset_Ioc (h0v) huH))
  have hcont : Continuous fun t ↦ (member E).drift.activity.ν * ((1 - (member E).drift.activity.g) ^ 2 -
      convexQuadratic R (act E i t ω)) + loadNormSq (activityLoading G i) :=
    (continuous_const.mul (continuous_const.sub
      ((convex_smooth hR).continuous.comp (act_continuous E i ω)))).add continuous_const
  have hbd : ∫ t in Ioc v u, gen t ∂timeMeasure ≤
      ∫ t in Ioc v u, ((member E).drift.activity.ν * ((1 - (member E).drift.activity.g) ^ 2 -
        convexQuadratic R (act E i t ω)) + loadNormSq (activityLoading G i)) ∂timeMeasure :=
    integral_mono_ae (hint.mono_set (Ioc_subset_Ioc (h0v) huH)) hcont.integrableOn_Ioc
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (h0v) huH) hb)
  change _ = (∫ t in Ioc 0 u, gen t ∂timeMeasure) + _ at hu
  change _ = (∫ t in Ioc 0 v, gen t ∂timeMeasure) + _ at hv
  linarith

end
end MindFormal.A1648OwnNoiseOmission
