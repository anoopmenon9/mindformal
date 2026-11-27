import MindFormal.Tools.DurationIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A stationary sequence of concatenated encounters, represented on its
whole path space. `splice` is the concatenation identity at the actual next
encounter, and `stationary` is stationarity under an encounter shift.
Neither field asserts stationarity under elapsed-time shifts. -/
structure StationaryConcatenation (τ : Ω → ℝ≥0) (state : Ω × ℝ → Y) where
  next : Ω → Ω
  stationary : MeasurePreserving next μ μ
  splice : ∀ ω t, 0 ≤ t → state (ω, (τ ω : ℝ) + t) = state (next ω, t)

omit [IsProbabilityMeasure μ] in
private theorem window_outer_integrable (τ : Ω → ℝ≥0) (hτ : Measurable τ)
    (g : Ω × ℝ → ℝ)
    (hi : Integrable g (DurationOccupation.timeMeasure μ τ)) :
    Integrable (fun ω ↦ ∫ t in Ico 0 (τ ω : ℝ), g (ω, t)) μ := by
  have hh : Integrable ((DurationOccupation.window τ).indicator g) (μ.prod volume) :=
    (integrable_indicator_iff (DurationOccupation.window_measurable hτ)).mpr hi
  have ho := hh.integral_prod_left
  apply ho.congr
  exact Filter.Eventually.of_forall fun ω ↦ by
    change (∫ t, (Ico 0 (τ ω : ℝ)).indicator (fun t ↦ g (ω, t)) t) = _
    exact integral_indicator measurableSet_Ico

/-- Elapsed-time stationarity follows by cancellation of the two end
pieces. Only encounter stationarity and the actual concatenation identity
are used. Durations need not be bounded or constant. -/
theorem stationary_time_reads (τ : Ω → ℝ≥0) (hτ : Measurable τ)
    (state : Ω × ℝ → Y) (hs : Measurable state)
    (C : StationaryConcatenation (μ := μ) τ state)
    (_positive : DurationOccupation.mean μ τ ≠ 0)
    (finite : DurationOccupation.mean μ τ ≠ ∞)
    (f : Y → ℝ) (hf : Measurable f) (b : ℝ) (hb : ∀ y, ‖f y‖ ≤ b)
    (h : ℝ) (hh : 0 ≤ h) :
    (∫ y, f y ∂DurationOccupation.occupation μ τ (fun p ↦ state (p.1, p.2 + h))) =
      ∫ y, f y ∂DurationOccupation.occupation μ τ state := by
  let g : Ω → ℝ → ℝ := fun ω t ↦ f (state (ω, t))
  have hg : Measurable (Function.uncurry g) := hf.comp hs
  have : IsFiniteMeasure (DurationOccupation.timeMeasure μ τ) :=
    ⟨by rw [DurationOccupation.timeMeasure_mass μ hτ]; exact finite.lt_top⟩
  have hi : Integrable (Function.uncurry g) (DurationOccupation.timeMeasure μ τ) :=
    Integrable.of_bound hg.aestronglyMeasurable b (.of_forall fun p ↦ hb _)
  have hs' : Measurable (fun p : Ω × ℝ ↦ state (p.1, p.2 + h)) :=
    hs.comp (measurable_fst.prodMk (measurable_snd.add_const h))
  have hi' : Integrable (fun p : Ω × ℝ ↦ g p.1 (p.2 + h))
      (DurationOccupation.timeMeasure μ τ) :=
    Integrable.of_bound (hf.comp hs').aestronglyMeasurable b (.of_forall fun p ↦ hb _)
  let J : Ω → ℝ := fun ω ↦ ∫ t in Ico 0 h, g ω t
  have hJ : Integrable J μ := by
    let short : Ω → ℝ≥0 := fun _ ↦ ⟨h, hh⟩
    have : IsFiniteMeasure (DurationOccupation.timeMeasure μ short) :=
      ⟨by rw [DurationOccupation.timeMeasure_mass μ (show Measurable short from measurable_const),
        DurationOccupation.mean]
          simp only [short, lintegral_const, measure_univ, mul_one]
          exact ENNReal.coe_lt_top⟩
    exact window_outer_integrable short measurable_const (Function.uncurry g)
      (Integrable.of_bound hg.aestronglyMeasurable b (.of_forall fun p ↦ hb _))
  have hJnext : Integrable (fun ω ↦ J (C.next ω)) μ :=
    C.stationary.integrable_comp_of_integrable hJ
  have hJmean : (∫ ω, J (C.next ω) ∂μ) = ∫ ω, J ω ∂μ := by
    calc
      _ = ∫ ω, J ω ∂μ.map C.next :=
        (integral_map C.stationary.measurable.aemeasurable
          (by simpa only [C.stationary.map_eq] using hJ.aestronglyMeasurable)).symm
      _ = _ := by rw [C.stationary.map_eq]
  have htInt (ω : Ω) (a c : ℝ) : IntervalIntegrable (g ω) volume a c := by
    have hm : Measurable (g ω) := hg.comp (measurable_const.prodMk measurable_id)
    exact ⟨Integrable.of_bound hm.aestronglyMeasurable b (.of_forall fun t ↦ hb _),
      Integrable.of_bound hm.aestronglyMeasurable b (.of_forall fun t ↦ hb _)⟩
  have heq (ω : Ω) : (∫ t in Ico 0 (τ ω : ℝ), g ω (t + h)) =
      (∫ t in Ico 0 (τ ω : ℝ), g ω t) + J (C.next ω) - J ω := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (htInt ω 0 h) (htInt ω h ((τ ω : ℝ) + h))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (htInt ω 0 (τ ω)) (htInt ω (τ ω) ((τ ω : ℝ) + h))
    have htail : (∫ t in (τ ω : ℝ)..((τ ω : ℝ) + h), g ω t) = J (C.next ω) := by
      calc
        _ = ∫ t in (0 : ℝ)..h, g ω ((τ ω : ℝ) + t) := by
          simpa only [add_zero] using
            (intervalIntegral.integral_comp_add_left (g ω) (τ ω : ℝ) (a := 0) (b := h)).symm
        _ = ∫ t in (0 : ℝ)..h, g (C.next ω) t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hh] at ht
          exact congrArg f (C.splice ω t ht.1)
        _ = _ := by
          dsimp only [J]
          rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hh]
    have hshift : (∫ t in Ico 0 (τ ω : ℝ), g ω (t + h)) =
        ∫ t in h..((τ ω : ℝ) + h), g ω t := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (τ ω).coe_nonneg,
        intervalIntegral.integral_comp_add_right, zero_add]
    rw [hshift]
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (τ ω).coe_nonneg]
    have hJω : J ω = ∫ t in (0 : ℝ)..h, g ω t := by
      dsimp only [J]
      rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hh]
    rw [← hJω] at h1
    rw [htail] at h2
    linarith
  have hc := window_outer_integrable τ hτ (Function.uncurry g) hi
  have hmeans : (∫ ω, ∫ t in Ico 0 (τ ω : ℝ), g ω (t + h) ∂volume ∂μ) =
      ∫ ω, ∫ t in Ico 0 (τ ω : ℝ), g ω t ∂volume ∂μ := by
    simp_rw [heq]
    have hsub := integral_sub (hc.add hJnext) hJ
    have hadd := integral_add hc hJnext
    simp only [Pi.add_apply, Function.uncurry_apply_pair] at hsub hadd
    rw [hsub, hadd, hJmean]
    ring
  rw [DurationOccupation.occupation_integral μ hτ hs' f hf hi',
    DurationOccupation.occupation_integral μ hτ hs f hf hi, hmeans]

end
end MindFormal.A678NativeEncounter
