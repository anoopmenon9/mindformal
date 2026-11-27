import MindFormal.Tools.GroupsWorld.ProgressiveParameters
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Localize a measurable progressive input by its positive occupation
outside a bounded ball. No pathwise supremum measurability is assumed. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {ℱ : Filtration ℝ≥0 mΩ}

def excessIndicator (u : ℝ≥0 → Ω → I → ℝ) (U : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if U < ‖u t ω‖ then 1 else 0

def excessOccupation (u : ℝ≥0 → Ω → I → ℝ) (U : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  runInt (excessIndicator u U)

def occupationController (u : ℝ≥0 → Ω → I → ℝ) (U : ℝ≥0) : ℝ≥0 → Ω → Unit → ℝ :=
  fun t ω _ ↦ excessOccupation u U t ω

def occupationStop (u : ℝ≥0 → Ω → I → ℝ) (U : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ k : ℕ, exitTime (occupationController u U) ((k + 1 : ℝ≥0)⁻¹) ω

theorem progressive_excessIndicator {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (U : ℝ≥0) : Progressive ℱ (excessIndicator u U) := by
  intro t
  let : MeasurableSpace Ω := ℱ t
  have hm := (hu t).measurable.norm
  exact (measurable_const.ite
    (measurableSet_lt measurable_const hm) measurable_const).stronglyMeasurable

omit mΩ in
theorem norm_excessIndicator_le (u : ℝ≥0 → Ω → I → ℝ) (U : ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    ‖excessIndicator u U t ω‖ ≤ 1 := by
  unfold excessIndicator
  split_ifs <;> norm_num

theorem measurable_excessIndicator_path {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (U : ℝ≥0) (ω : Ω) :
    Measurable fun t ↦ excessIndicator u U t ω := by
  unfold excessIndicator
  exact measurable_const.ite
    (measurableSet_lt measurable_const (measurable_progressive_path hu ω).norm) measurable_const

theorem continuous_excessOccupation {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (U : ℝ≥0) (ω : Ω) :
    Continuous fun t ↦ excessOccupation u U t ω :=
  continuous_runInt (norm_excessIndicator_le u U) (measurable_excessIndicator_path hu U) ω

theorem adapted_excessOccupation {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (U : ℝ≥0) : StronglyAdapted ℱ (excessOccupation u U) :=
  stronglyAdapted_runInt (progressive_excessIndicator hu U)

theorem isStoppingTime_occupationStop [ℱ.IsRightContinuous]
    {u : ℝ≥0 → Ω → I → ℝ} (hu : Progressive ℱ u) (U : ℝ≥0) :
    IsStoppingTime ℱ (occupationStop u U) := by
  apply IsStoppingTime.iInf
  intro k
  exact isStoppingTime_exitTime
    (fun t ↦ (show Continuous (fun x : ℝ ↦ fun _ : Unit ↦ x) from
      continuous_pi fun _ ↦ continuous_id).comp_stronglyMeasurable
        (adapted_excessOccupation hu U t))
    (fun ω ↦ continuous_pi fun _ ↦ continuous_excessOccupation hu U ω) _

theorem excessOccupation_zero_of_le_stop {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (U : ℝ≥0) (ω : Ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ occupationStop u U ω) : excessOccupation u U t ω = 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, excessOccupation, runInt]
  have hbound : ∀ k : ℕ, ‖excessOccupation u U t ω‖ ≤ ((k + 1 : ℝ≥0)⁻¹ : ℝ≥0) := by
    intro k
    have h := norm_le_of_le_exitTime
      (Z := occupationController u U)
      (continuous_pi fun _ ↦ continuous_excessOccupation hu U ω)
      (pos_iff_ne_zero.mpr ht0) (ht.trans (iInf_le _ k))
    exact (norm_le_pi_norm (occupationController u U t ω) ()).trans h
  have hlim : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
      one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound))
    (norm_nonneg _))

theorem ae_input_le_of_le_occupationStop {u : ℝ≥0 → Ω → I → ℝ}
    (hu : Progressive ℱ u) (U : ℝ≥0) (ω : Ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ occupationStop u U ω) :
    ∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t → ‖u s ω‖ ≤ U := by
  have hi : IntegrableOn (fun s ↦ excessIndicator u U s ω) (Ioc 0 t) timeMeasure :=
    Measure.integrableOn_of_bounded (M := 1) (by
      rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]
      exact ENNReal.ofReal_ne_top) (measurable_excessIndicator_path hu U ω).aestronglyMeasurable
      (.of_forall fun s ↦ norm_excessIndicator_le u U s ω)
  have hzero := excessOccupation_zero_of_le_stop hu U ω ht
  have ha : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 t)), excessIndicator u U s ω = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s ↦ by
      unfold excessIndicator
      split_ifs <;> norm_num) hi).mp hzero
  rw [ae_restrict_iff' measurableSet_Ioc] at ha
  filter_upwards [ha] with s hs hsI
  have h := hs hsI
  by_contra hbad
  simp only [excessIndicator, lt_of_not_ge hbad, ite_true] at h
  exact one_ne_zero h

end
end MindFormal.GroupsWorld
