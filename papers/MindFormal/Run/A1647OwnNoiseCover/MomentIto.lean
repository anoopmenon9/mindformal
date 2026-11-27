/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.Dynamics
import MindFormal.Run.A1625LongOmission.MomentWindow
import MindFormal.Run.A1624ActivityCover.MomentIto

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration A699Shared
  A891MomentSupport A1046GeneralNoiseAttention
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ) (floor : FloorOnly E) {G : Fin N → ℝ}
  {W : Fin N → ℝ≥0 → Ω → ℝ} (D : ActivityNoise E G W)

/-- The scalar Itô row on the finite activity Brownian vector. -/
abbrev actRow (G : Fin N → ℝ) (H : ℝ≥0) (i : Fin N) : OriginalRow ℱ μ H (Fin N) :=
  constantOriginalRow H (A1625LongOmission.activityLoading G i)

theorem represented_increment (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, rowCont D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i) t ω =
      G i * (W i t ω - W i 0 ω) := by
  filter_upwards [constantOriginalRow_integral D.brownian H
    (A1625LongOmission.activityLoading G i)] with ω hw t ht
  classical
  rw [hw t, min_eq_left ht]
  simp [A1625LongOmission.activityLoading, ite_mul]

private theorem represented_activity (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H,
      originalInnovation E (.inr (.inl i)) t ω =
        rowCont D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i) t ω := by
  filter_upwards [D.original, represented_increment E D i H, E.normal.net, E.normal.zero]
    with ω hn hr hnet hz t ht
  have h0 : originalInnovation E (.inr (.inl i)) 0 ω = 0 := by
    simp [originalInnovation, CountableScopeRepair.CompleteProjection.coordinateInnovation,
      hnet () 0, (hz ()).1, (hz ()).2]
  rw [hn i t, hr t ht, mul_sub, ← hn i 0, h0, sub_zero]

/-- The drift and stochastic remainder leave the run's own lower regulator. -/
private def floorPush (i : Fin N) (H : ℝ≥0) (s : ℝ≥0) (ω : Ω) : ℝ :=
  act E i s ω - act E i 0 ω - rowCont D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i) s ω -
    timePrimitive H (fun t ↦ actDrift E i t ω) s

include floor in
private theorem floorPush_eq (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ s ≤ H, floorPush E D i H s ω = E.normal.lower () s ω (.inr (.inl i)) := by
  filter_upwards [represented_activity E D i H, E.normal.net, E.normal.upper_absent]
    with ω hn hnet hu s hs
  have h := hn s hs
  unfold originalInnovation CountableScopeRepair.CompleteProjection.coordinateInnovation at h
  rw [hnet (), Pi.sub_apply, hu () _ (floor.upper () _) s, sub_zero] at h
  change act E i s ω - act E i 0 ω -
    (∫ t in Ioc 0 s, actDrift E i t ω ∂timeMeasure) - _ = _ at h
  unfold floorPush timePrimitive
  rw [min_eq_left hs]
  linarith only [h]

include floor in
private theorem floorPush_regulator (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ floorPush E D i H s ω) (Icc 0 H) ∧
      MonotoneOn (fun s ↦ floorPush E D i H s ω) (Icc 0 H) ∧
      ∀ a d : ℝ≥0, a ≤ d → d ≤ H → (∀ s ∈ Icc a d, 0 < act E i s ω) →
        floorPush E D i H a ω = floorPush E D i H d ω := by
  filter_upwards [floorPush_eq E floor D i H, E.normal.lower_monotone, E.normal.lower_support]
    with ω he hm hs
  refine ⟨(((continuous_apply _).comp (E.normal.lower_continuous () ω)).continuousOn.congr
    fun s ht ↦ he s ht.2), ?_, ?_⟩
  · intro a ha d hd had
    change floorPush E D i H a ω ≤ floorPush E D i H d ω
    rw [he a ha.2, he d hd.2]
    exact hm () _ had
  · intro a d had hd hpos
    rw [he a (had.trans hd), he d hd]
    exact hs () _ 0 (floor.activity () i) a d had hpos

theorem convex_grad (i : Fin N) {R : ℝ} (hR : 0 < R) (t : ℝ≥0) (ω : Ω) :
    |deriv (convexQuadratic R) (act E i t ω)| ≤ 2 * R := by
  rw [deriv_convex hR]
  exact convex_first_bound hR _

/-- The martingale term of the convex test's Itô expansion. -/
def convexMartingale (i : Fin N) (H : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    ℝ≥0 → Ω → ℝ :=
  rowCont D.brownian H (scalarItoRow H (actRow (ℱ := ℱ) (μ := μ) G H i) (X := act E i)
    (act_predictable E i) (convex_smooth hR) (convex_grad E i hR))

include floor in
/-- The convex test has the same Itô identity at every time of the
horizon. Its derivative vanishes at the floor. -/
private theorem convex_ito (i : Fin N) (H : ℝ≥0) {R : ℝ}
    (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ∀ s ≤ H,
      convexQuadratic R (act E i s ω) - convexQuadratic R (act E i 0 ω) =
        (∫ t in Ioc 0 s, scalarItoGenerator (actRow (ℱ := ℱ) (μ := μ) G H i)
          (convexQuadratic R) (act E i) (actDrift E i) t ω ∂timeMeasure) +
        convexMartingale E D i H hR s ω := by
  have hreg := floorPush_regulator E floor D i H
  have hi := reflected_original_ito_all D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i)
    (act E i 0) (fun s ω ↦ act E i s ω - act E i 0 ω -
      rowCont D.brownian H (actRow (ℱ := ℱ) (μ := μ) G H i) s ω)
    (act E i) (actDrift E i) (floorPush E D i H)
    (.of_forall fun ω s ↦ by ring) (act_measurable E i 0)
    (fun s ↦ ((act_measurable E i s).sub (act_measurable E i 0)).sub
      (((rowCont_adapted _ H _ s).mono (ℱ.le s)).measurable))
    (act_predictable E i) (act_continuous E i)
    (actDrift_integrable E i H)
    (.of_forall fun ω s _ ↦ by unfold floorPush; ring)
    (hreg.mono fun _ h ↦ h.1) (hreg.mono fun _ h ↦ h.2.1) (hreg.mono fun _ h ↦ h.2.2)
    ((act_nonneg E).mono fun _ hn s _ ↦ hn i s) (convex_smooth hR) (convex_grad E i hR)
  filter_upwards [hi] with ω h s hs
  have he := h s hs
  rw [deriv_convex hR, convex_first_zero, zero_mul, add_zero] at he
  exact he

private theorem energy_sections (i : Fin N) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      rowEnergyDensity (actRow (ℱ := ℱ) (μ := μ) G H i) (t, ω) = (G i) ^ 2 :=
  original_row_sections (by
    filter_upwards [constantRow_energy (ℱ := ℱ) (μ := μ) H
      (A1625LongOmission.activityLoading G i)] with z hz
    exact hz.trans (A1625LongOmission.activityLoading_norm (G := G) i))

private theorem generator_bound (i : Fin N) (H : ℝ≥0)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂timeMeasure.restrict (Ioc 0 H),
      scalarItoGenerator (actRow (ℱ := ℱ) (μ := μ) G H i) (convexQuadratic R) (act E i)
          (actDrift E i) t ω ≤
        (mind E).activity.ν * ((1 - (mind E).activity.g) ^ 2 -
          convexQuadratic R (act E i t ω)) + (G i) ^ 2 := by
  filter_upwards [energy_sections (ℱ := ℱ) (μ := μ) (G := G) i H, act_nonneg E]
    with ω he hn
  filter_upwards [he] with t ht
  have hν := (mind E).activity.ν_pos
  have hT := (actTarget_bounds E i t ω).2.le
  have hd := convex_dissipation hR (hn i t) hT
  have h2 := convex_second_bounds hR (act E i t ω)
  have hL := sq_nonneg (G i)
  unfold scalarItoGenerator actDrift
  rw [deriv_convex hR, deriv_convex_first hR, ht]
  have hm := mul_le_mul_of_nonneg_left hd hν.le
  have hs : convexSecond R (act E i t ω) * (G i) ^ 2 ≤ 2 * (G i) ^ 2 :=
    mul_le_mul_of_nonneg_right h2.2 hL
  nlinarith

private theorem generator_integrable (i : Fin N) (H : ℝ≥0)
    {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂μ, IntegrableOn (fun t ↦ scalarItoGenerator
      (actRow (ℱ := ℱ) (μ := μ) G H i) (convexQuadratic R) (act E i) (actDrift E i) t ω)
      (Ioc 0 H) timeMeasure := by
  filter_upwards [energy_sections (ℱ := ℱ) (μ := μ) (G := G) i H, actDrift_integrable E i H]
    with ω he hb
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
    hb.bdd_mul hc1.aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact convex_grad E i hR t ω)
  have h2 : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * (G i) ^ 2)) (Ioc 0 H) timeMeasure :=
    (by fun_prop : Continuous fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * (G i) ^ 2)).integrableOn_Ioc
  have h2' : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (deriv (deriv (convexQuadratic R))
      (act E i t ω) * rowEnergyDensity (actRow (ℱ := ℱ) (μ := μ) G H i) (t, ω)))
      (Ioc 0 H) timeMeasure :=
    h2.congr_fun_ae (by filter_upwards [he] with t ht; rw [ht])
  exact h1.add h2'

include floor in
/-- **(12), pathwise.** Between any two times of the horizon the convex test grows by at most
its dissipative bound plus the martingale increment. -/
theorem convex_step (i : Fin N) (H : ℝ≥0) {R : ℝ}
    (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ∀ v u : ℝ≥0, v ≤ u → u ≤ H →
      convexQuadratic R (act E i u ω) - convexQuadratic R (act E i v ω) -
          (convexMartingale E D i H hR u ω - convexMartingale E D i H hR v ω) ≤
        ∫ t in Ioc v u, ((mind E).activity.ν * ((1 - (mind E).activity.g) ^ 2 -
          convexQuadratic R (act E i t ω)) + (G i) ^ 2) ∂timeMeasure := by
  filter_upwards [convex_ito E floor D i H hR, generator_bound E (G := G) i H hR,
    generator_integrable E (G := G) i H hR] with ω hito hb hint v u hvu huH
  set gen := fun t ↦ scalarItoGenerator (actRow (ℱ := ℱ) (μ := μ) G H i)
    (convexQuadratic R) (act E i) (actDrift E i) t ω
  have h0v : (0 : ℝ≥0) ≤ v := bot_le
  have hu := hito u huH
  have hv := hito v (hvu.trans huH)
  have hsplit : ∫ t in Ioc 0 u, gen t ∂timeMeasure =
      (∫ t in Ioc 0 v, gen t ∂timeMeasure) + ∫ t in Ioc v u, gen t ∂timeMeasure := by
    rw [← Ioc_union_Ioc_eq_Ioc (h0v) hvu]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc le_rfl (hvu.trans huH)))
      (hint.mono_set (Ioc_subset_Ioc (h0v) huH))
  have hcont : Continuous fun t ↦ (mind E).activity.ν * ((1 - (mind E).activity.g) ^ 2 -
      convexQuadratic R (act E i t ω)) + (G i) ^ 2 :=
    (continuous_const.mul (continuous_const.sub
      ((convex_smooth hR).continuous.comp (act_continuous E i ω)))).add continuous_const
  have hbd : ∫ t in Ioc v u, gen t ∂timeMeasure ≤
      ∫ t in Ioc v u, ((mind E).activity.ν * ((1 - (mind E).activity.g) ^ 2 -
        convexQuadratic R (act E i t ω)) + (G i) ^ 2) ∂timeMeasure :=
    integral_mono_ae (hint.mono_set (Ioc_subset_Ioc (h0v) huH)) hcont.integrableOn_Ioc
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc (h0v) huH) hb)
  change _ = (∫ t in Ioc 0 u, gen t ∂timeMeasure) + _ at hu
  change _ = (∫ t in Ioc 0 v, gen t ∂timeMeasure) + _ at hv
  linarith


end
end MindFormal.A1647OwnNoiseCover
