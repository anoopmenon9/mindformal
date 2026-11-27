import MindFormal.Tools.A735HeldSurvival.ChangePath
import MindFormal.Tools.A735HeldSurvival.UnitDensity
import MindFormal.Tools.A699Shared.ScalarChange
import MindFormal.Tools.A699Shared.HeldLaw
import MindFormal.Tools.A699Shared.ReferenceRace
import MindFormal.Tools.BrownianReflectionPrinciple
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G21, the density of the held reflected passage. A bounded progressive
drift change (the actual OU drift, read through the requirement window)
makes the held path, up to its first hit, the driftless reflection of an
equivalent Brownian source. The driftless passage has a density; equivalence
of the two measures carries null sets back. Hence the held passage time has
an absolutely continuous law. -/

namespace MindFormal.A735HeldSurvival
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld
open MindFormal.A699Shared DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

/-- The requirement window `[0, c]` applied to an activity. -/
def clampLevel (c x : ℝ) : ℝ := max 0 (min x c)

theorem clampLevel_le {c x : ℝ} (hx : 0 ≤ x) : clampLevel c x ≤ x :=
  max_le hx (min_le_left _ _)

theorem clampLevel_eq {c x : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) : clampLevel c x = x := by
  rw [clampLevel, min_eq_left hxc, max_eq_right hx]

theorem clampLevel_abs {c x : ℝ} (hc : 0 ≤ c) : |clampLevel c x| ≤ c := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le hc (min_le_right _ _)

theorem clampLevel_continuous (c : ℝ) : Continuous (clampLevel c) := by
  unfold clampLevel
  fun_prop

/-- The compact driftless unit reflected passage of level `L`. -/
def driftlessHit (H : ℝ≥0) (L : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ)) : ℝ≥0∞ :=
  compactFirstHit H.coe_nonneg L (scalarOU H.coe_nonneg 0 0 0 (loadedCompactPath 1 H w))

theorem driftlessHit_measurable (H : ℝ≥0) (L : ℝ) : Measurable (driftlessHit H L) :=
  (compactFirstHit_measurable H.coe_nonneg L).comp (heldPath_measurable 0 1 H 0 0)

theorem driftlessHit_le_iff (H : ℝ≥0) (L : ℝ) (w : C(Icc (0 : ℝ≥0) H, ℝ))
    {s : ℝ≥0} (hs : s ≤ H) :
    driftlessHit H L w ≤ s ↔ ∃ t : HorizonTime (H : ℝ), (t : ℝ) ≤ s ∧
      L ≤ scalarOU H.coe_nonneg 0 0 0 (loadedCompactPath 1 H w) t := by
  rw [driftlessHit, compactFirstHit_le]
  constructor
  · rintro ⟨u, hu, hL⟩
    refine ⟨⟨u, u.coe_nonneg, (show (u : ℝ) ≤ H by exact_mod_cast hu.trans hs)⟩,
      by exact_mod_cast hu, ?_⟩
    rwa [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _
      ⟨u.coe_nonneg, (show (u : ℝ) ≤ H by exact_mod_cast hu.trans hs)⟩] at hL
  · rintro ⟨t, ht, hL⟩
    refine ⟨t.val.toNNReal, ?_, ?_⟩
    · exact Real.toNNReal_le_iff_le_coe.mpr ht
    · rw [ContinuousMap.coe_IccExtend, Real.coe_toNNReal _ t.property.1,
        Set.IccExtend_val]
      exact hL

/-- Two first-hit times with the same window comparisons agree inside the window. -/
theorem eq_of_le_iff {a b : ℝ≥0∞} {H : ℝ≥0} (ha : a ≤ H)
    (h : ∀ s : ℝ≥0, s ≤ H → (a ≤ s ↔ b ≤ s)) : a = b := by
  lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top ha
  have haH : a ≤ H := by exact_mod_cast ha
  have hb : b ≤ a := (h a haH).mp le_rfl
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hb
  have hbH : b ≤ H := (show (b : ℝ≥0) ≤ a by exact_mod_cast hb).trans haH
  exact le_antisymm ((h b hbH).mpr le_rfl) hb

set_option maxHeartbeats 1000000 in
-- The driver identity transports compact-time subtypes and interval integrals.
/-- Pathwise core of the drift change: with the corrected driver `w`, the
held path hits `c` within the window exactly when the driftless unit
reflection of `w` hits `c/ς`. -/
theorem held_hit_iff_driftless (ν : ℝ≥0) (T : ℝ) {ς : ℝ} (c : ℝ) (hς : 0 < ς)
    (H : ℝ≥0) (b : ℝ≥0 → ℝ) (hb : Continuous b) (w : C(Icc (0 : ℝ≥0) H, ℝ))
    (hw : ∀ t : Icc (0 : ℝ≥0) H, w t = b t - ∫ s in Ioc 0 (t : ℝ≥0),
      -(ν : ℝ) * (T - clampLevel c (globalScalar ν T 0 (fun r ↦ ς * b r)
        (hb.const_mul ς) s)) / ς ∂timeMeasure)
    (s : ℝ≥0) (hs : s ≤ H) :
    (∃ t ≤ s, c ≤ globalScalar ν T 0 (fun r ↦ ς * b r) (hb.const_mul ς) t) ↔
      driftlessHit H (c / ς) w ≤ s := by
  let X := globalScalar ν T 0 (fun r ↦ ς * b r) (hb.const_mul ς)
  have hXc : Continuous X := globalScalar_continuous ν T le_rfl _ (hb.const_mul ς)
  have hXn (t : ℝ≥0) : 0 ≤ X t := globalScalar_nonneg ν T le_rfl _ _ t
  have hX0 : X 0 = 0 := globalScalar_zero ν T le_rfl _ (hb.const_mul ς)
  let x := restrictScalar H X hXc
  have hx := globalScalar_dynamics ν T le_rfl _ (hb.const_mul ς) H
  let g : ℝ → ℝ := fun r ↦ (ν : ℝ) * (clampLevel c (X r.toNNReal) - X r.toNNReal)
  have hgc : Continuous g := by
    have : Continuous fun r : ℝ ↦ X r.toNNReal := hXc.comp continuous_real_toNNReal
    exact continuous_const.mul (((clampLevel_continuous c).comp this).sub this)
  let v := loadedCompactPath 1 H w
  have hshift : ScalarDynamics H.coe_nonneg x (ς • v) g := by
    apply scalarDynamics_driver_shift hx (hgc.intervalIntegrable _ _)
    intro t
    have hw1 := hw ⟨⟨t, t.property.1⟩, bot_le, t.property.2⟩
    have hw0 := hw ⟨0, le_rfl, bot_le⟩
    simp only [Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero] at hw0
    rw [setIntegral_Ioc_timeMeasure] at hw1
    change ς * (1 * (w ⟨⟨t, t.property.1⟩, bot_le, t.property.2⟩ - w ⟨0, le_rfl, bot_le⟩)) -
      ς * (1 * (w ⟨0, le_rfl, bot_le⟩ - w ⟨0, le_rfl, bot_le⟩)) =
      ς * b t.val.toNNReal - ς * b (0 : ℝ).toNNReal + _
    rw [hw1, hw0]
    have hbt : b ⟨t, t.property.1⟩ = b t.val.toNNReal := by
      congr 1
      exact (Subtype.ext (Real.coe_toNNReal _ t.property.1)).symm
    have hb0 : b (0 : ℝ≥0) = b (0 : ℝ).toNNReal := by rw [Real.toNNReal_zero]
    rw [hbt, hb0]
    have hint : (∫ r in (0 : ℝ)..(t : ℝ), -(ν : ℝ) * (T - clampLevel c (X r.toNNReal)) / ς) =
        -(1 / ς) * ∫ r in (0 : ℝ)..(t : ℝ),
          ((ν : ℝ) * (T - X r.toNNReal) - g r) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      dsimp only [g]
      field_simp
      ring
    change ς * (1 * (b t.val.toNNReal -
      (∫ r in (0 : ℝ)..(t : ℝ), -(ν : ℝ) * (T - clampLevel c (X r.toNNReal)) / ς) -
        b (0 : ℝ).toNNReal)) - ς * (1 * (b (0 : ℝ).toNNReal - b (0 : ℝ).toNNReal)) =
      ς * b t.val.toNNReal - ς * b (0 : ℝ).toNNReal + _
    rw [hint]
    field_simp
    ring
  have hscale := scalarDynamics_smul hshift (inv_pos.mpr hς)
  have hv : ς⁻¹ • (ς • v) = v := by rw [smul_smul, inv_mul_cancel₀ hς.ne', one_smul]
  rw [hv] at hscale
  have heq := hit_equiv_of_forcing (L := c / ς) hscale
    (by simp only [ContinuousMap.smul_apply, smul_eq_mul]
        change ς⁻¹ * X (0 : ℝ).toNNReal = 0
        rw [Real.toNNReal_zero, hX0, mul_zero])
    (fun r ↦ by
      dsimp only [g]
      have h1 := clampLevel_le (c := c) (hXn (r : ℝ).toNNReal)
      have : (ν : ℝ) * (clampLevel c (X (r : ℝ).toNNReal) - X (r : ℝ).toNNReal) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ν.coe_nonneg (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hς.le) this)
    (fun r hr ↦ by
      simp only [ContinuousMap.smul_apply, smul_eq_mul] at hr
      have hXr : X (r : ℝ).toNNReal ≤ c := by
        change ς⁻¹ * X (r : ℝ).toNNReal ≤ c / ς at hr
        rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hς] at hr
        exact hr
      dsimp only [g]
      rw [clampLevel_eq (hXn _) hXr, sub_self, mul_zero, mul_zero])
    ⟨s, s.coe_nonneg, by exact_mod_cast hs⟩
  rw [driftlessHit_le_iff H (c / ς) w hs]
  constructor
  · rintro ⟨t, ht, hct⟩
    obtain ⟨u, hu, hL⟩ := heq.mp ⟨⟨t, t.coe_nonneg, by exact_mod_cast ht.trans hs⟩,
      (show (t : ℝ) ≤ s by exact_mod_cast ht), by
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        change c / ς ≤ ς⁻¹ * X (t : ℝ).toNNReal
        rw [Real.toNNReal_coe, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hct hς.le⟩
    exact ⟨u, hu, hL⟩
  · rintro ⟨u, hu, hL⟩
    obtain ⟨t, ht, hL'⟩ := heq.mpr ⟨u, hu, hL⟩
    refine ⟨(t : ℝ).toNNReal, Real.toNNReal_le_iff_le_coe.mpr ht, ?_⟩
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at hL'
    change c / ς ≤ ς⁻¹ * X (t : ℝ).toNNReal at hL'
    rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hς] at hL'
    exact hL'

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The compact driftless passage of the source paths is the unit reflected
passage of the continuous source, inside the window. -/
theorem driftless_source_iff (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) (L : ℝ) (ω : Ω)
    (s : ℝ≥0) (hs : s ≤ H) :
    driftlessHit H L (sourcePaths hB H ω ()) ≤ s ↔
      heldHit 0 0 1 (fun _ ↦ continuousSource hB ()) (fun ω ↦ continuousSource_continuous hB () ω)
        L ω ≤ s := by
  let Wc := fun r ↦ continuousSource hB () r ω
  have hWc : Continuous Wc := continuousSource_continuous hB () ω
  let X1 := globalScalar 0 0 0 (fun r ↦ 1 * Wc r) (hWc.const_mul 1)
  have hX1c : Continuous X1 := globalScalar_continuous 0 0 le_rfl _ (hWc.const_mul 1)
  have hx := globalScalar_dynamics 0 0 le_rfl _ (hWc.const_mul 1) H
  let v := loadedCompactPath 1 H (sourcePaths hB H ω ())
  have hshift : ScalarDynamics H.coe_nonneg (restrictScalar H X1 hX1c) v
      (fun r ↦ ((0 : ℝ≥0) : ℝ) * (0 - X1 r.toNNReal)) := by
    apply scalarDynamics_driver_shift hx (by simp)
    intro t
    simp only [NNReal.coe_zero, zero_mul, sub_self, intervalIntegral.integral_zero, add_zero]
    change 1 * (continuousSource hB () ⟨t, t.property.1⟩ ω - continuousSource hB () 0 ω) -
      1 * (continuousSource hB () 0 ω - continuousSource hB () 0 ω) =
        1 * Wc t.val.toNNReal - 1 * Wc (0 : ℝ).toNNReal
    have ht : (⟨t, t.property.1⟩ : ℝ≥0) = t.val.toNNReal :=
      (Subtype.ext (Real.coe_toNNReal _ t.property.1)).symm
    rw [ht, Real.toNNReal_zero]
    ring
  have heq : restrictScalar H X1 hX1c = scalarOU H.coe_nonneg 0 0 0 v := by
    apply held_scalar_eq H.coe_nonneg 0 0 le_rfl _ _ _ _
    · apply hshift.congr_forcing
      intro r _
      simp
    · change X1 (0 : ℝ).toNNReal = 0
      rw [Real.toNNReal_zero]
      exact globalScalar_zero 0 0 le_rfl _ _
  have hU : heldGlobal 0 0 1 (fun _ ↦ continuousSource hB ())
      (fun ω ↦ continuousSource_continuous hB () ω) = fun t ω' ↦
        globalScalar 0 0 0 (fun r ↦ 1 * continuousSource hB () r ω')
          ((continuousSource_continuous hB () ω').const_mul 1) t := rfl
  rw [driftlessHit_le_iff H L _ hs, heldHit, levelHit_le_iff (heldGlobal_continuous _ 0 0 1 ω), hU]
  rw [← heq]
  constructor
  · rintro ⟨t, ht, hL⟩
    exact ⟨t.val.toNNReal, Real.toNNReal_le_iff_le_coe.mpr ht, hL⟩
  · rintro ⟨t, ht, hL⟩
    exact ⟨⟨t, t.coe_nonneg, by exact_mod_cast ht.trans hs⟩, by exact_mod_cast ht, by
      change L ≤ X1 (t : ℝ).toNNReal
      rw [Real.toNNReal_coe]
      exact hL⟩

set_option maxHeartbeats 1000000 in
-- The change of measure and two pathwise identifications share one event.
/-- Within every window the held passage puts no mass on a Lebesgue-null set. -/
theorem held_hit_window_null (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {ς c : ℝ} (hς : 0 < ς)
    (hcpos : 0 < c) (H : ℝ≥0) {N : Set ℝ} (hNm : MeasurableSet N) (hN : volume N = 0) :
    μ {ω | heldHit ν T ς B hc c ω ≤ H ∧ heldTime ν T ς B hc c ω ∈ N} = 0 := by
  let X := heldGlobal ν T ς B hc
  have hXa := heldGlobal_adapted hB hc ν T ς
  have hXc := heldGlobal_continuous hc ν T ς
  let u : ℝ≥0 → Ω → Unit → ℝ := fun s ω _ ↦ -(ν : ℝ) * (T - clampLevel c (X s ω)) / ς
  have hφ : Continuous fun x : ℝ ↦ fun _ : Unit ↦ -(ν : ℝ) * (T - clampLevel c x) / ς :=
    continuous_pi fun _ ↦ ((continuous_const.mul
      (continuous_const.sub (clampLevel_continuous c))).div_const ς)
  have hua : StronglyAdapted ℱ u := fun t ↦ hφ.comp_stronglyMeasurable (hXa t)
  have huc : ∀ ω, Continuous fun t ↦ u t ω := fun ω ↦ hφ.comp (hXc ω)
  have hu : Progressive ℱ u := hua.isStronglyProgressive_of_continuous huc
  let U : ℝ≥0 := ⟨(ν : ℝ) * (|T| + c) / ς, by positivity⟩
  have hU (t : ℝ≥0) (ω : Ω) : ‖u t ω‖ ≤ U := by
    apply (pi_norm_le_iff_of_nonneg U.coe_nonneg).mpr
    intro _
    change |-(ν : ℝ) * (T - clampLevel c (X t ω)) / ς| ≤ (ν : ℝ) * (|T| + c) / ς
    rw [abs_div, abs_of_pos hς, abs_mul, abs_neg, abs_of_nonneg ν.coe_nonneg]
    apply div_le_div_of_nonneg_right _ hς.le
    apply mul_le_mul_of_nonneg_left _ ν.coe_nonneg
    exact (abs_sub _ _).trans (add_le_add le_rfl (clampLevel_abs hcpos.le))
  obtain ⟨Q, _, hQμ, -, W, hW, hw⟩ := progressive_change_with_price hB hu U hU H
  -- the pathwise window identity on the original ground
  have hpath : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, s ≤ H →
      (heldHit ν T ς B hc c ω ≤ s ↔ driftlessHit H (c / ς) (W ω ()) ≤ s) := by
    filter_upwards [hw] with ω hω s hs
    rw [heldHit, levelHit_le_iff (hXc ω)]
    exact held_hit_iff_driftless ν T c hς H (fun r ↦ B () r ω) (hc ω) (W ω ())
      (fun t ↦ hω () t) s hs
  let A : Set (Unit → C(Icc (0 : ℝ≥0) H, ℝ)) :=
    {w | driftlessHit H (c / ς) (w ()) ≤ H ∧ (driftlessHit H (c / ς) (w ())).toReal ∈ N}
  have hAm : MeasurableSet A := by
    have hm : Measurable fun w : Unit → C(Icc (0 : ℝ≥0) H, ℝ) ↦
        driftlessHit H (c / ς) (w ()) :=
      (driftlessHit_measurable H (c / ς)).comp (measurable_pi_apply ())
    exact (measurableSet_le hm measurable_const).inter
      ((ENNReal.measurable_toReal.comp hm) hNm)
  have hsub : {ω | heldHit ν T ς B hc c ω ≤ H ∧ heldTime ν T ς B hc c ω ∈ N} ≤ᵐ[μ]
      W ⁻¹' A := by
    filter_upwards [hpath] with ω hω ⟨hH, hN'⟩
    have he := eq_of_le_iff hH hω
    refine ⟨he ▸ hH, ?_⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, heldHit ν T ς B hc c ω = (r : ℝ≥0∞) :=
      ⟨_, (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hH)).symm⟩
    have hτ : heldTime ν T ς B hc c ω = r := by
      unfold heldTime
      rw [hr]
      rfl
    change (driftlessHit H (c / ς) (W ω ())).toReal ∈ N
    rw [← he, hr, ENNReal.coe_toReal, ← hτ]
    exact hN'
  have hS : μ ((sourcePaths hB H) ⁻¹' A) = 0 := by
    let hB' := BrownianFiltration.singleton_natural (continuousSource_brownian hB ())
      (continuousSource_measurable hB ())
    have hac := unit_hit_ac hB' (fun ω ↦ continuousSource_continuous hB () ω)
      (div_pos hcpos hς)
    have hnull : μ {ω | heldTime 0 0 1 (fun _ ↦ continuousSource hB ())
        (fun ω ↦ continuousSource_continuous hB () ω) (c / ς) ω ∈ N} = 0 := by
      have := hac hN
      rwa [Measure.map_apply (heldTime_measurable hB' _ 0 0 1 _) hNm] at this
    apply measure_mono_null _ hnull
    intro ω ⟨hH, hN'⟩
    have hiff : ∀ s : ℝ≥0, s ≤ H → (driftlessHit H (c / ς) (sourcePaths hB H ω ()) ≤ s ↔
        heldHit 0 0 1 (fun _ ↦ continuousSource hB ())
          (fun ω ↦ continuousSource_continuous hB () ω) (c / ς) ω ≤ s) :=
      fun s hs ↦ driftless_source_iff hB H (c / ς) ω s hs
    have he := eq_of_le_iff hH hiff
    obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, driftlessHit H (c / ς) (sourcePaths hB H ω ()) =
        (r : ℝ≥0∞) :=
      ⟨_, (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hH)).symm⟩
    have hτ : heldTime 0 0 1 (fun _ ↦ continuousSource hB ())
        (fun ω ↦ continuousSource_continuous hB () ω) (c / ς) ω = r := by
      unfold heldTime
      rw [← he, hr]
      rfl
    change heldTime 0 0 1 _ _ (c / ς) ω ∈ N
    rw [hτ]
    have h2 : (driftlessHit H (c / ς) (sourcePaths hB H ω ())).toReal ∈ N := hN'
    rwa [hr, ENNReal.coe_toReal] at h2
  have hQ : Q (W ⁻¹' A) = 0 := by
    rw [hW.measure_mem_eq hAm]
    exact hS
  exact measure_mono_null_ae hsub (hQμ.2 hQ)

/-- RT1.6: the held reflected passage time has an absolutely continuous law;
its survival function therefore has a density `f = -S'`. -/
theorem held_hit_ac (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) (ν : ℝ≥0) (T : ℝ) {ς c : ℝ} (hς : 0 < ς)
    (hcpos : 0 < c) : μ.map (heldTime ν T ς B hc c) ≪ volume := by
  intro N hN
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  apply measure_mono_null hNN'
  rw [Measure.map_apply (heldTime_measurable hB hc ν T ς c) hN'm]
  have hcover : heldTime ν T ς B hc c ⁻¹' N' ⊆ {ω | heldHit ν T ς B hc c ω = ⊤} ∪
      ⋃ n : ℕ, {ω | heldHit ν T ς B hc c ω ≤ (n : ℝ≥0) ∧ heldTime ν T ς B hc c ω ∈ N'} := by
    intro ω hω
    by_cases ht : heldHit ν T ς B hc c ω = ⊤
    · exact Or.inl ht
    · right
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ht
      obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
      refine mem_iUnion.mpr ⟨n, ?_, hω⟩
      rw [← hr]
      exact WithTop.coe_le_coe.mpr (by exact_mod_cast hn)
  exact measure_mono_null hcover (measure_union_null
    (held_passage_law hB hc ν T hς.ne' hcpos).1
    (measure_iUnion_null fun n ↦ held_hit_window_null hB hc ν T hς hcpos n hN'm hN'0))

end
end MindFormal.A735HeldSurvival
