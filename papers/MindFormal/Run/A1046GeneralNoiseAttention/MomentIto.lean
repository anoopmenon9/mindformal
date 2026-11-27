/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.Margins
import MindFormal.Tools.A699Shared.ReflectedOriginalIto
import MindFormal.Tools.A699Shared.ConstantFiltration
import MindFormal.Tools.A699Shared.PredictableSections
import MindFormal.Tools.A891MomentSupport.ConvexQuadratic
import MindFormal.Tools.A891MomentSupport.TimeDensity
import MindFormal.Tools.GroupsWorld.ContinuousIdentification
set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, (12), pathwise: Itô's formula for the convex tests
`f_R(x) = 2R(√(R² + x²) − R)` of the actual activity of a general-noise run with this activity row constant. The floor term
vanishes since `f_R'(0) = 0`, and with `0 ≤ T_i < 1 − g` the generator is at most
`ν((1 − g)² − f_R(x_i)) + G_i²`. Every writer stays live: the drift reads the run's own target. -/

namespace MindFormal.A1046GeneralNoiseAttention
noncomputable section
open MindFormal.A1029AttentionTiming
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration A699Shared
  A891MomentSupport
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

instance groundProbability (E : NoiseExperiment Ω N n T Λ J 𝒩) :
    IsProbabilityMeasure E.ground.μ :=
  E.ground.probability

/-- The ground's sources form a Brownian basis of its filtration. -/
theorem groundBasis (E : NoiseExperiment Ω N n T Λ J 𝒩) :
    BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
  ⟨E.ground.isBrownian, E.ground.adapted, E.ground.joint_independent,
    E.ground.future_independent⟩

/-- Only one named activity row is constant. The original-driver identity is on the
primitive noise interface, before constructing the run; every other row is unrestricted. -/
class ActivityRow (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) where
  loading : J → ℝ
  amplitude : ∀ z ∈ instanceArgumentDomain,
    E.mind.amplitude z (.inr (.inl i)) = loading
  original : ∀ᵐ ω ∂E.ground.μ, ∀ t,
    (𝒩.driver E.noise).path t ω (.inr (.inl i)) =
      loadedSum loading E.ground.brownian t ω

/-- On the construction event the total run reads the primitive driver, at every coordinate. -/
theorem primitive_driver (E : NoiseExperiment Ω N n T Λ J 𝒩) {ω : Ω}
    (hω : E.data.toPhysicalNoiseData.Good ω) (t : ℝ≥0)
    (c : CoordinateIndex (Fin N) n T Λ) :
    (E.data.toPhysicalNoiseData.globalData ω).driver t c = (𝒩.driver E.noise).path t ω c := by
  classical
  change (if hz : E.data.toPhysicalNoiseData.Good ω then
      (⟨fun t ↦ E.data.toPhysicalNoiseData.driver.path t ω, hz.1⟩ :
        C(ℝ≥0, MindState (Fin N) n T Λ)) else 0) t c = _
  rw [dite_eq_left_of_eq_true (eq_true hω)]
  rfl

/-- Content `i`'s actual activity on the run of draw `ω`. -/
def act (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) (t : ℝ≥0) (ω : Ω) : ℝ :=
  mindActivity ((E.data.toPhysicalNoiseData.globalData ω).state t) i

/-- Content `i`'s constant activity loading row. -/
abbrev actRow (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] : J → ℝ :=
  ActivityRow.loading (E := E) (i := i)

/-- Content `i`'s constant row as an original predictable row on the horizon `H`. -/
abbrev actOrig (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0) :
    OriginalRow E.ground.filtration E.ground.μ H J :=
  constantOriginalRow H (actRow E i)

/-- The time integral over `(0, H]` of a function on the real line is its time-measure
integral on `ℝ≥0`. -/
theorem integrableOn_time {g : ℝ → ℝ} {H : ℝ≥0} (hg : IntervalIntegrable g volume 0 H) :
    IntegrableOn (fun s : ℝ≥0 ↦ g s) (Ioc 0 H) timeMeasure := by
  have he := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le H.coe_nonneg] at hg
  change Integrable _ (volume.restrict _) at hg
  rw [← timeMeasure_map_interval H, he.integrable_map_iff] at hg
  exact hg

theorem act_continuous (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) (ω : Ω) :
    Continuous fun t ↦ act E i t ω := by
  unfold act mindActivity
  exact (continuous_apply _).comp
    ((E.data.toPhysicalNoiseData.globalData ω).state.continuous.comp NNReal.continuous_coe)

theorem act_nonneg (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) (t : ℝ≥0) (ω : Ω) :
    0 ≤ act E i t ω :=
  ((E.data.toPhysicalNoiseData.globalData ω).realPath t).property.1 i

theorem act_adapted (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) :
    StronglyAdapted E.ground.filtration (act E i) := by
  intro t
  have h := (physicalBrownian_adapted_stopping E.data.toPhysicalNoiseData).1 t
  have hm : Measurable[E.ground.filtration t]
      (fun ω ↦ (E.data.toPhysicalNoiseData.globalData ω).path t) := h
  have he : act E i t = fun ω ↦
      mindActivity ((E.data.toPhysicalNoiseData.globalData ω).path t).val i := by
    funext ω
    unfold act
    change mindActivity ((E.data.toPhysicalNoiseData.globalData ω).path
      (t : ℝ).toNNReal).val i = _
    rw [Real.toNNReal_coe]
  rw [he]
  exact ((continuous_apply _).comp continuous_subtype_val).measurable.comp hm
    |>.stronglyMeasurable

theorem act_measurable (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) (t : ℝ≥0) :
    Measurable (act E i t) :=
  ((act_adapted E i t).mono (E.ground.filtration.le t)).measurable

theorem act_predictable (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) :
    IsStronglyPredictable E.ground.filtration (act E i) :=
  (act_adapted E i).isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (act_continuous E i ω).continuousWithinAt

/-- On one event, the run's activity innovation is the original row integral at every time. -/
theorem act_driver (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t ≤ H,
      (E.data.toPhysicalNoiseData.globalData ω).driver t (.inr (.inl i)) -
        (E.data.toPhysicalNoiseData.globalData ω).driver 0 (.inr (.inl i)) =
      rowCont (groundBasis E) H (constantOriginalRow H (actRow E i)) t ω := by
  filter_upwards [physicalBrownian_good_ae E.data.toPhysicalNoiseData,
    ActivityRow.original (E := E) (i := i),
    constantOriginalRow_integral (groundBasis E) H (actRow E i)] with ω hg ho hc t ht
  rw [primitive_driver E hg, primitive_driver E hg, ho t, ho 0, hc t, min_eq_left ht]
  unfold loadedSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The run's activity drift `ν(T_i − x_i)`. -/
def actDrift (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (E.data.toPhysicalNoiseData.globalData ω).data.activity.ν *
    ((E.data.toPhysicalNoiseData.globalData ω).target i s - act E i s ω)

/-- The finite-variation part left after the drift: the floor push. -/
def actPush (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    ℝ :=
  act E i s ω - act E i 0 ω -
    rowCont (groundBasis E) H (constantOriginalRow H (actRow E i)) s ω -
    timePrimitive H (fun t ↦ actDrift E i t ω) s

theorem actDrift_integrable (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) (H : ℝ≥0)
    (ω : Ω) : IntegrableOn (fun s ↦ actDrift E i s ω) (Ioc 0 H) timeMeasure := by
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hT := G.target_integrable i H.coe_nonneg
  have hx : IntervalIntegrable (fun s : ℝ ↦ mindActivity (G.state s) i) volume 0 H :=
    ((continuous_apply _).comp G.state.continuous).intervalIntegrable _ _
  exact integrableOn_time ((hT.sub hx).const_mul G.data.activity.ν)

/-- The push is the run's own floor regulator. -/
theorem actPush_eq (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ s ≤ H,
      actPush E i H s ω = (E.data.toPhysicalNoiseData.globalData ω).realPush s i := by
  filter_upwards [act_driver E i H] with ω hd s hs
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

theorem actPush_regulator (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ContinuousOn (fun s ↦ actPush E i H s ω) (Icc 0 H) ∧
      MonotoneOn (fun s ↦ actPush E i H s ω) (Icc 0 H) ∧
      ∀ a d : ℝ≥0, a ≤ d → d ≤ H → (∀ s ∈ Icc a d, 0 < act E i s ω) →
        actPush E i H a ω = actPush E i H d ω := by
  filter_upwards [actPush_eq E i H] with ω hp
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hrefl := physicalGlobal_reflection_field G i
  refine ⟨?_, ?_, ?_⟩
  · exact (((continuous_apply i).comp G.realPush.continuous).comp
      NNReal.continuous_coe).continuousOn.congr fun s hs ↦ hp s hs.2
  · intro a ha b hb hab
    change actPush E i H a ω ≤ actPush E i H b ω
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

theorem convex_grad (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) {R : ℝ} (hR : 0 < R)
    (s : ℝ≥0) (ω : Ω) : |deriv (convexQuadratic R) (act E i s ω)| ≤ 2 * R := by
  rw [deriv_convex hR]
  exact convex_first_bound hR _

/-- The martingale term of the convex test's Itô expansion. -/
def actMart (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    ℝ≥0 → Ω → ℝ :=
  rowCont (groundBasis E) H (scalarItoRow H (constantOriginalRow H (actRow E i))
    (act_predictable E i) (convex_smooth hR) (convex_grad E i hR))

/-- **Itô for the convex test** on one event at every time of the horizon; the floor term is
zero. -/
theorem act_convex_ito (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0) {R : ℝ}
    (hR : 0 < R) :
    ∀ᵐ ω ∂E.ground.μ, ∀ s ≤ H,
      convexQuadratic R (act E i s ω) - convexQuadratic R (act E i 0 ω) =
        (∫ t in Ioc 0 s, scalarItoGenerator (actOrig E i H)
          (convexQuadratic R) (act E i) (actDrift E i) t ω ∂timeMeasure) +
        actMart E i H hR s ω := by
  have hreg := actPush_regulator E i H
  have hi := reflected_original_ito_all (groundBasis E) H (constantOriginalRow H (actRow E i))
    (act E i 0) (fun s ω ↦ act E i s ω - act E i 0 ω -
      rowCont (groundBasis E) H (constantOriginalRow H (actRow E i)) s ω)
    (act E i) (actDrift E i) (actPush E i H)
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

theorem act_energy (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      rowEnergyDensity (actOrig E i H) (t, ω) = loadNormSq (actRow E i) :=
  original_row_sections (constantRow_energy H (actRow E i))

theorem act_generator_bound (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂E.ground.μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      scalarItoGenerator (actOrig E i H) (convexQuadratic R) (act E i)
          (actDrift E i) t ω ≤
        E.mind.drift.activity.ν * ((1 - E.mind.drift.activity.g) ^ 2 -
          convexQuadratic R (act E i t ω)) + loadNormSq (actRow E i) := by
  filter_upwards [act_energy E i H] with ω he
  filter_upwards [he] with t ht
  set G := E.data.toPhysicalNoiseData.globalData ω
  have hν : 0 < E.mind.drift.activity.ν := G.data.activity.ν_pos
  have hT := (G.target_bounds i t).2.le
  have hd := convex_dissipation hR (act_nonneg E i t ω) hT
  have h2 := convex_second_bounds hR (act E i t ω)
  have hL := loadNormSq_nonneg (actRow E i)
  unfold scalarItoGenerator actDrift
  rw [deriv_convex hR, deriv_convex_first hR, ht]
  change convexFirst R (act E i t ω) * (E.mind.drift.activity.ν * (G.target i t - act E i t ω)) +
    1 / 2 * (convexSecond R (act E i t ω) * loadNormSq (actRow E i)) ≤ _
  have hg : G.data.activity.g = E.mind.drift.activity.g := rfl
  rw [hg] at hd
  have hm := mul_le_mul_of_nonneg_left hd hν.le
  have hs : convexSecond R (act E i t ω) * loadNormSq (actRow E i) ≤ 2 * loadNormSq (actRow E i) :=
    mul_le_mul_of_nonneg_right h2.2 hL
  nlinarith

theorem act_generator_integrable (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂E.ground.μ, IntegrableOn (fun t ↦ scalarItoGenerator
      (actOrig E i H) (convexQuadratic R) (act E i) (actDrift E i) t ω)
      (Ioc 0 H) timeMeasure := by
  filter_upwards [act_energy E i H] with ω he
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
      (act E i t ω) * loadNormSq (actRow E i))) (Ioc 0 H) timeMeasure :=
    (by fun_prop : Continuous fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * loadNormSq (actRow E i))).integrableOn_Ioc
  have h2' : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * rowEnergyDensity (actOrig E i H) (t, ω))) (Ioc 0 H) timeMeasure :=
    h2.congr_fun_ae (by filter_upwards [he] with t ht; rw [ht])
  exact h1.add h2'

/-- **(12), pathwise.** Between any two times of the horizon the convex test grows by at most
its dissipative bound plus the martingale increment. -/
theorem act_convex_step (E : NoiseExperiment Ω N n T Λ J 𝒩) (i : Fin N) [ActivityRow E i] (H : ℝ≥0) {R : ℝ}
    (hR : 0 < R) :
    ∀ᵐ ω ∂E.ground.μ, ∀ v u : ℝ≥0, v ≤ u → u ≤ H →
      convexQuadratic R (act E i u ω) - convexQuadratic R (act E i v ω) -
          (actMart E i H hR u ω - actMart E i H hR v ω) ≤
        ∫ t in Ioc v u, (E.mind.drift.activity.ν * ((1 - E.mind.drift.activity.g) ^ 2 -
          convexQuadratic R (act E i t ω)) + loadNormSq (actRow E i)) ∂timeMeasure := by
  filter_upwards [act_convex_ito E i H hR, act_generator_bound E i H hR,
    act_generator_integrable E i H hR] with ω hito hb hint v u hvu huH
  set gen := fun t ↦ scalarItoGenerator (actOrig E i H) (convexQuadratic R) (act E i)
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
      convexQuadratic R (act E i t ω)) + loadNormSq (actRow E i) :=
    (continuous_const.mul (continuous_const.sub
      ((convex_smooth hR).continuous.comp (act_continuous E i ω)))).add continuous_const
  have hbd : ∫ t in Ioc v u, gen t ∂timeMeasure ≤
      ∫ t in Ioc v u, (E.mind.drift.activity.ν * ((1 - E.mind.drift.activity.g) ^ 2 -
        convexQuadratic R (act E i t ω)) + loadNormSq (actRow E i)) ∂timeMeasure :=
    integral_mono_ae (hint.mono_set (Ioc_subset_Ioc (h0v) huH)) hcont.integrableOn_Ioc
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (h0v) huH) hb)
  change _ = (∫ t in Ioc 0 u, gen t ∂timeMeasure) + _ at hu
  change _ = (∫ t in Ioc 0 v, gen t ∂timeMeasure) + _ at hv
  linarith

end
end MindFormal.A1046GeneralNoiseAttention
