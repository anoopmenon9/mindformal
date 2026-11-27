import MindFormal.Tools.BrownianOccupation.Basic
import MindFormal.Tools.BrownianTubeSupport
set_option linter.style.header false

/-! Finite-horizon sign spells with positive Brownian probability.
These are seeds for a block proof, not almost-sure recurrence or an
occupation-oscillation theorem. -/

namespace MindFormal.BrownianOccupation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A positive final interval contributes all of its length to the
closed-horizon nonnegative occupation. -/
theorem positiveTime_ge_of_positive_on {x : ℝ≥0 → ℝ} {a H : ℝ≥0} (haH : a ≤ H)
    (hx : ∀ t ∈ Icc a H, 0 < x t) :
    (H : ℝ) - a ≤ positiveTime (fun t ↦ x t.toNNReal) H := by
  have hsub : Icc (a : ℝ) H ⊆ Icc 0 H ∩ {t : ℝ | 0 ≤ x t.toNNReal} := by
    intro t ht
    refine ⟨⟨a.2.trans ht.1, ht.2⟩, (hx t.toNNReal ⟨?_, ?_⟩).le⟩
    · exact (Real.le_toNNReal_iff_coe_le (a.2.trans ht.1)).mpr ht.1
    · exact Real.toNNReal_le_iff_le_coe.mpr ht.2
  have h := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset inter_subset_left isCompact_Icc.measure_ne_top)
  simpa only [positiveTime, duration, Real.volume_real_Icc_of_le (show (a : ℝ) ≤ H from haH)]
    using h

/-- A negative final interval confines all nonnegative occupation to
the initial interval. Its length is at most `a`, including endpoints. -/
theorem positiveTime_le_of_negative_on {x : ℝ≥0 → ℝ} {a H : ℝ≥0}
    (hx : ∀ t ∈ Icc a H, x t < 0) :
    positiveTime (fun t ↦ x t.toNNReal) H ≤ (a : ℝ) := by
  have hsub : Icc 0 (H : ℝ) ∩ {t : ℝ | 0 ≤ x t.toNNReal} ⊆ Icc 0 a := by
    intro t ht
    refine ⟨ht.1.1, le_of_not_gt fun hat ↦ ?_⟩
    have han : a ≤ t.toNNReal :=
      (Real.le_toNNReal_iff_coe_le (a.2.trans hat.le)).mpr hat.le
    have hHn : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.1.2
    exact (hx t.toNNReal ⟨han, hHn⟩).not_ge ht.2
  have h := measureReal_mono (μ := volume) hsub isCompact_Icc.measure_ne_top
  simpa [positiveTime, duration] using h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Every nonempty final interval separated from time zero has positive
probability of a strictly positive Brownian sign throughout. The control
ramps from zero and is then constant two; a radius-one tube suffices. -/
theorem positive_sign_spell_probability (hB : IsBrownianReal B μ) {a : ℝ≥0} (ha : 0 < a)
    (H : ℝ≥0) : 0 < μ {ω | ∀ t ∈ Icc a H, 0 < B t ω} := by
  let y : ℝ≥0 → ℝ := fun t ↦ 2 * min ((t : ℝ) / a) 1
  have hy : Continuous y := by fun_prop
  have hy0 : y 0 = 0 := by simp [y]
  have hp := BrownianTube.brownian_translatedTube hB y hy hy0 H (by norm_num : (0 : ℝ) < 1)
  apply hp.trans_le (measure_mono ?_)
  intro ω hω t ht
  have hya : y t = 2 := by
    have hrat : (1 : ℝ) ≤ (t : ℝ) / a := (one_le_div (show (0 : ℝ) < a from ha)).mpr ht.1
    simp only [y, min_eq_right hrat, mul_one]
  have h := (abs_lt.mp (hω t ht.2)).1
  rw [hya] at h
  linarith

/-- The negative sign-spell seed follows from the Brownian negation
law, not an assumption that positive and negative spells recur. -/
theorem negative_sign_spell_probability (hB : IsBrownianReal B μ) {a : ℝ≥0} (ha : 0 < a)
    (H : ℝ≥0) : 0 < μ {ω | ∀ t ∈ Icc a H, B t ω < 0} := by
  simpa only [Pi.neg_apply, neg_pos] using positive_sign_spell_probability hB.neg ha H

/-- Positive probability of occupation within `a` of the entire
horizon. This finite-horizon statement is not a limsup conclusion. -/
theorem large_occupation_probability (hB : IsBrownianReal B μ) {a H : ℝ≥0}
    (ha : 0 < a) (haH : a ≤ H) :
    0 < μ {ω | (H : ℝ) - a ≤ positiveTime (fun t ↦ B t.toNNReal ω) H} :=
  (positive_sign_spell_probability hB ha H).trans_le
    (measure_mono fun _ hω ↦ positiveTime_ge_of_positive_on haH hω)

/-- Positive probability of occupation at most `a` on a finite horizon.
An infinite-time recurrence argument is still needed for the liminf. -/
theorem small_occupation_probability (hB : IsBrownianReal B μ) {a : ℝ≥0}
    (ha : 0 < a) (H : ℝ≥0) :
    0 < μ {ω | positiveTime (fun t ↦ B t.toNNReal ω) H ≤ (a : ℝ)} :=
  (negative_sign_spell_probability hB ha H).trans_le
    (measure_mono fun _ hω ↦ positiveTime_le_of_negative_on hω)

end
end MindFormal.BrownianOccupation
