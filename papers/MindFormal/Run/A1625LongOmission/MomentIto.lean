/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1625LongOmission.MomentWindow

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1625LongOmission
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration A699Shared A891MomentSupport
open A1029AttentionTiming A695LearningValue CompanionBounds DeterministicBrownianShift.Joint
open A1046GeneralNoiseAttention (act act_measurable act_nonneg act_continuous
  act_predictable actDrift actDrift_integrable convex_grad compactOUDriver_measurable)
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
  {E : NoiseExperiment Ω N n T Λ J 𝒩} {G : Fin N → ℝ}
  (C : ActivityNoise E G)

private abbrev actOrig (E : NoiseExperiment Ω N n T Λ J 𝒩) (G : Fin N → ℝ)
    (i : Fin N) (H : ℝ≥0) : OriginalRow E.ground.filtration E.ground.μ H (Fin N) :=
  constantOriginalRow H (activityLoading G i)

/-- The finite-variation part left after the drift: the floor push. -/
private def actPush (i : Fin N) (H : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    ℝ :=
  act E i s ω - act E i 0 ω -
    rowCont C.brownian H (constantOriginalRow H (activityLoading G i)) s ω -
    timePrimitive H (fun t ↦ actDrift E i t ω) s

/-- The push is the run's own floor regulator. -/
private theorem actPush_eq (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ s ≤ H,
      actPush C i H s ω = (E.data.toPhysicalNoiseData.globalData ω).realPush s i := by
  filter_upwards [activity_increment_ae C i H] with ω hd s hs
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hinc := G.activity_increment i le_rfl s.coe_nonneg
  have h0 : G.realPush 0 i = 0 := (physicalGlobal_reflection_field G i).1
  have htp : timePrimitive H (fun t ↦ actDrift E i t ω) s =
      ∫ x in (0 : ℝ)..s, G.data.activity.ν * (G.target i x - mindActivity (G.state x) i) := by
    rw [timePrimitive_eq_interval H _ hs]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le s.coe_nonneg] at hx
    simp only [actDrift, act, Real.coe_toNNReal _ hx.1]
    rfl
  have hdr := hd s hs
  simp only [Real.toNNReal_coe, Real.toNNReal_zero] at hinc
  unfold actPush act
  rw [htp, ← hdr]
  change mindActivity (G.state s) i - mindActivity (G.state ((0 : ℝ≥0) : ℝ)) i - _ - _ = _
  rw [NNReal.coe_zero]
  linarith

private theorem actPush_regulator (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ContinuousOn (fun s ↦ actPush C i H s ω) (Icc 0 H) ∧
      MonotoneOn (fun s ↦ actPush C i H s ω) (Icc 0 H) ∧
      ∀ a d : ℝ≥0, a ≤ d → d ≤ H → (∀ s ∈ Icc a d, 0 < act E i s ω) →
        actPush C i H a ω = actPush C i H d ω := by
  filter_upwards [actPush_eq C i H] with ω hp
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hrefl := physicalGlobal_reflection_field G i
  refine ⟨?_, ?_, ?_⟩
  · exact (((continuous_apply i).comp G.realPush.continuous).comp
      NNReal.continuous_coe).continuousOn.congr fun s hs ↦ hp s hs.2
  · intro a ha b hb hab
    change actPush C i H a ω ≤ actPush C i H b ω
    rw [hp a ha.2, hp b hb.2]
    exact hrefl.2.2.1 (mem_Ici.mpr a.coe_nonneg) (mem_Ici.mpr b.coe_nonneg) hab
  · intro a d had hd hpos
    rw [hp a (had.trans hd), hp d hd]
    apply hrefl.2.2.2 a d a.coe_nonneg had
    intro t ht
    have ht0 : 0 ≤ t := a.coe_nonneg.trans ht.1
    have := hpos t.toNNReal ⟨Real.le_toNNReal_iff_coe_le ht0 |>.mpr ht.1,
      Real.toNNReal_le_iff_le_coe.mpr ht.2⟩
    unfold act at this
    rwa [Real.coe_toNNReal _ ht0] at this

/-- The martingale term of the convex test's Itô expansion. -/
def actMart (i : Fin N) (H : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    ℝ≥0 → Ω → ℝ :=
  rowCont C.brownian H (scalarItoRow H (constantOriginalRow H (activityLoading G i))
    (act_predictable E i) (convex_smooth hR) (convex_grad E i hR))

/-- **Itô for the convex test** on one event at every time of the horizon; the floor term is
zero. -/
private theorem act_convex_ito (i : Fin N) (H : ℝ≥0) {R : ℝ}
    (hR : 0 < R) :
    ∀ᵐ ω ∂E.ground.μ, ∀ s ≤ H,
      convexQuadratic R (act E i s ω) - convexQuadratic R (act E i 0 ω) =
        (∫ t in Ioc 0 s, scalarItoGenerator (actOrig E G i H)
          (convexQuadratic R) (act E i) (actDrift E i) t ω ∂timeMeasure) +
        actMart C i H hR s ω := by
  have hreg := actPush_regulator C i H
  have hi := reflected_original_ito_all C.brownian H (constantOriginalRow H (activityLoading G i))
    (act E i 0) (fun s ω ↦ act E i s ω - act E i 0 ω -
      rowCont C.brownian H (constantOriginalRow H (activityLoading G i)) s ω)
    (act E i) (actDrift E i) (actPush C i H)
    (.of_forall fun ω s ↦ by ring) (act_measurable E i 0)
    (fun s ↦ ((act_measurable E i s).sub (act_measurable E i 0)).sub
      (((rowCont_adapted _ H _ s).mono (E.ground.filtration.le s)).measurable))
    (act_predictable E i) (act_continuous E i)
    (.of_forall fun ω ↦ actDrift_integrable E i H ω)
    (.of_forall fun ω s _ ↦ by unfold actPush; ring)
    (hreg.mono fun _ h ↦ h.1) (hreg.mono fun _ h ↦ h.2.1) (hreg.mono fun _ h ↦ h.2.2)
    (.of_forall fun ω s _ ↦ act_nonneg E i s ω) (convex_smooth hR) (convex_grad E i hR)
  filter_upwards [hi] with ω h s hs
  have he := h s hs
  rw [deriv_convex hR, convex_first_zero, zero_mul, add_zero] at he
  exact he

private theorem act_energy (E : NoiseExperiment Ω N n T Λ J 𝒩) (G : Fin N → ℝ) (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      rowEnergyDensity (actOrig E G i H) (t, ω) = loadNormSq (activityLoading G i) :=
  original_row_sections (constantRow_energy H (activityLoading G i))

private theorem act_generator_bound (i : Fin N) (H : ℝ≥0)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      scalarItoGenerator (actOrig E G i H) (convexQuadratic R) (act E i)
          (actDrift E i) t ω ≤
        E.mind.drift.activity.ν * ((1 - E.mind.drift.activity.g) ^ 2 -
          convexQuadratic R (act E i t ω)) + loadNormSq (activityLoading G i) := by
  filter_upwards [act_energy E G i H] with ω he
  filter_upwards [he] with t ht
  set P := E.data.toPhysicalNoiseData.globalData ω
  have hν : 0 < E.mind.drift.activity.ν := P.data.activity.ν_pos
  have hT := (P.target_bounds i t).2.le
  have hd := convex_dissipation hR (act_nonneg E i t ω) hT
  have h2 := convex_second_bounds hR (act E i t ω)
  have hL := loadNormSq_nonneg (activityLoading G i)
  unfold scalarItoGenerator actDrift
  rw [deriv_convex hR, deriv_convex_first hR, ht]
  change convexFirst R (act E i t ω) * (E.mind.drift.activity.ν * (P.target i t - act E i t ω)) +
    1 / 2 * (convexSecond R (act E i t ω) * loadNormSq (activityLoading G i)) ≤ _
  have hg : P.data.activity.g = E.mind.drift.activity.g := rfl
  rw [hg] at hd
  have hm := mul_le_mul_of_nonneg_left hd hν.le
  have hs : convexSecond R (act E i t ω) * loadNormSq (activityLoading G i) ≤ 2 * loadNormSq (activityLoading G i) :=
    mul_le_mul_of_nonneg_right h2.2 hL
  nlinarith

private theorem act_generator_integrable (i : Fin N) (H : ℝ≥0)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂E.ground.μ, IntegrableOn (fun t ↦ scalarItoGenerator
      (actOrig E G i H) (convexQuadratic R) (act E i) (actDrift E i) t ω)
      (Ioc 0 H) timeMeasure := by
  filter_upwards [act_energy E G i H] with ω he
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
    (actDrift_integrable E i H ω).bdd_mul hc1.aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact convex_grad E i hR t ω)
  have h2 : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * loadNormSq (activityLoading G i))) (Ioc 0 H) timeMeasure :=
    (by fun_prop : Continuous fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * loadNormSq (activityLoading G i))).integrableOn_Ioc
  have h2' : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * rowEnergyDensity (actOrig E G i H) (t, ω))) (Ioc 0 H) timeMeasure :=
    h2.congr_fun_ae (by filter_upwards [he] with t ht; rw [ht])
  exact h1.add h2'

/-- **(12), pathwise.** Between any two times of the horizon the convex test grows by at most
its dissipative bound plus the martingale increment. -/
theorem act_convex_step (i : Fin N) (H : ℝ≥0) {R : ℝ}
    (hR : 0 < R) :
    ∀ᵐ ω ∂E.ground.μ, ∀ v u : ℝ≥0, v ≤ u → u ≤ H →
      convexQuadratic R (act E i u ω) - convexQuadratic R (act E i v ω) -
          (actMart C i H hR u ω - actMart C i H hR v ω) ≤
        ∫ t in Ioc v u, (E.mind.drift.activity.ν * ((1 - E.mind.drift.activity.g) ^ 2 -
          convexQuadratic R (act E i t ω)) + loadNormSq (activityLoading G i)) ∂timeMeasure := by
  filter_upwards [act_convex_ito C i H hR, act_generator_bound (E := E) (G := G) i H hR,
    act_generator_integrable (E := E) (G := G) i H hR] with ω hito hb hint v u hvu huH
  set gen := fun t ↦ scalarItoGenerator (actOrig E G i H) (convexQuadratic R) (act E i)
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
  have hcont : Continuous fun t ↦ E.mind.drift.activity.ν * ((1 - E.mind.drift.activity.g) ^ 2 -
      convexQuadratic R (act E i t ω)) + loadNormSq (activityLoading G i) :=
    (continuous_const.mul (continuous_const.sub
      ((convex_smooth hR).continuous.comp (act_continuous E i ω)))).add continuous_const
  have hbd : ∫ t in Ioc v u, gen t ∂timeMeasure ≤
      ∫ t in Ioc v u, (E.mind.drift.activity.ν * ((1 - E.mind.drift.activity.g) ^ 2 -
        convexQuadratic R (act E i t ω)) + loadNormSq (activityLoading G i)) ∂timeMeasure :=
    integral_mono_ae (hint.mono_set (Ioc_subset_Ioc (h0v) huH)) hcont.integrableOn_Ioc
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (h0v) huH) hb)
  change _ = (∫ t in Ioc 0 u, gen t ∂timeMeasure) + _ at hu
  change _ = (∫ t in Ioc 0 v, gen t ∂timeMeasure) + _ at hv
  linarith

end
end MindFormal.A1625LongOmission
