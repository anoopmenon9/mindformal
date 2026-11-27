import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
set_option linter.style.header false

/-! Lebesgue occupation on closed physical-time windows. No stochastic or
clock assertion is built into these definitions. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory
open scoped ENNReal

/-- Time spent in a set during the closed window `[0,H]`. Endpoints have
zero Lebesgue measure, but the definition retains them explicitly. -/
def duration (s : Set ℝ) (H : ℝ) : ℝ := volume.real (Icc 0 H ∩ s)

/-- Every finite-window occupation is a nonnegative real number. -/
theorem duration_nonneg (s : Set ℝ) (H : ℝ) : 0 ≤ duration s H :=
  ENNReal.toReal_nonneg

/-- A finite physical-time window bounds the occupation of any set,
without a measurability assumption on that set. -/
theorem duration_le {s : Set ℝ} {H : ℝ} (hH : 0 ≤ H) : duration s H ≤ H := by
  have h := measureReal_mono (inter_subset_left : Icc 0 H ∩ s ⊆ Icc 0 H)
    (isCompact_Icc.measure_ne_top : volume (Icc (0 : ℝ) H) ≠ ∞)
  simpa only [duration, Real.volume_real_Icc_of_le hH, sub_zero] using h

/-- Occupation increases when its time window increases, even if the
set itself is not measurable. All windows here have finite Lebesgue measure. -/
theorem duration_monotone (s : Set ℝ) : Monotone (duration s) := by
  intro H K h
  apply measureReal_mono
  · exact inter_subset_inter_left _ (Icc_subset_Icc_right h)
  · exact measure_ne_top_of_subset inter_subset_left isCompact_Icc.measure_ne_top

/-- Enlarging the occupied set increases its finite-window duration. -/
theorem duration_mono_set {s t : Set ℝ} (h : s ⊆ t) (H : ℝ) :
    duration s H ≤ duration t H := by
  exact measureReal_mono (inter_subset_inter_right _ h)
    (measure_ne_top_of_subset inter_subset_left isCompact_Icc.measure_ne_top)

/-- Nonnegative-sign occupation, with contact at zero included. -/
def positiveTime (x : ℝ → ℝ) (H : ℝ) : ℝ := duration {t | 0 ≤ x t} H

/-- Strict-positive occupation agrees with nonnegative occupation when
the path's nonnegative-time zero set has zero Lebesgue measure. -/
theorem positiveTime_eq_strict {x : ℝ → ℝ}
    (hz : volume (Ici 0 ∩ {t | x t = 0}) = 0) (H : ℝ) :
    positiveTime x H = duration {t | 0 < x t} H := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  have hzero : ∀ᵐ t ∂(volume : Measure ℝ), ¬ (0 ≤ t ∧ x t = 0) := by
    change volume {t | 0 ≤ t ∧ x t = 0} = 0 at hz
    simpa only [ae_iff, not_not] using hz
  filter_upwards [hzero] with t ht
  apply propext
  change (t ∈ Icc 0 H ∧ 0 ≤ x t) ↔ (t ∈ Icc 0 H ∧ 0 < x t)
  exact and_congr_right fun htime ↦
    ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm (fun he ↦ ht ⟨htime.1, he⟩)), fun h ↦ h.le⟩

/-- The preceding pause window contains a path zero. Its left end is
truncated at time zero, as in the physical-time error in ST15. -/
def zeroWindow (x : ℝ → ℝ) (θ t : ℝ) : Prop :=
  ∃ u ∈ Icc (max 0 (t - θ)) t, x u = 0

/-- Time whose preceding truncated pause window contains a zero. -/
def zeroTime (x : ℝ → ℝ) (θ H : ℝ) : ℝ := duration {t | zeroWindow x θ t} H

/-- A zero-neighbourhood error is nonnegative and increases with horizon. -/
theorem zeroTime_monotone (x : ℝ → ℝ) (θ : ℝ) : Monotone (zeroTime x θ) :=
  duration_monotone _

/-- Finite-window occupation of a jointly measurable random set is
measurable in the sample. No independence or stochastic law is required. -/
theorem measurable_duration {Ω : Type*} [MeasurableSpace Ω]
    {s : Set (Ω × ℝ)} (hs : MeasurableSet s) (H : ℝ) :
    Measurable (fun ω ↦ duration {t | (ω, t) ∈ s} H) := by
  have hm : Measurable (fun p : Ω × ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator hs
  have hi := hm.lintegral_prod_right' (ν := (volume : Measure ℝ).restrict (Icc 0 H))
  have he (ω : Ω) :
      (∫⁻ t in Icc 0 H, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, t)) =
        volume (Icc 0 H ∩ {t | (ω, t) ∈ s}) := by
    have hsection : MeasurableSet {t | (ω, t) ∈ s} := hs.preimage
      (measurable_const.prodMk measurable_id)
    change (∫⁻ t in Icc 0 H, {t | (ω, t) ∈ s}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) = _
    rw [lintegral_indicator hsection, lintegral_one, Measure.restrict_apply_univ,
      Measure.restrict_apply hsection, inter_comm]
  simpa only [duration, Measure.real, ← he] using hi.ennreal_toReal

/-- The occupation fraction of a jointly measurable real random path
is measurable for every fixed real horizon. -/
theorem measurable_positiveTime {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω × ℝ → ℝ} (hX : Measurable X) (H : ℝ) :
    Measurable (fun ω ↦ positiveTime (fun t ↦ X (ω, t)) H) :=
  measurable_duration (measurableSet_le measurable_const hX) H

end
end MindFormal.BrownianOccupation
