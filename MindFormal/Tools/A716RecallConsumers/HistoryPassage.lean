/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.A716RecallConsumers.PassageStart
import MindFormal.Tools.A699Shared.CalibratedRegularity

/-! The physical calibrated read from every nonnegative entering activity. -/

set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
open A699Shared

def historyPassage (ν χ α T x H : ℝ) : ℝ :=
  if α ≤ x then 1 else if H ≤ 0 then 0 else calibratedPassage ν χ T α x H

theorem history_reference_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) {ν χ α T x : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx : 0 ≤ x) (H : ℝ≥0) :
    μ.real {ω | ∃ t ≤ H, α ≤ calibratedReference hB ν χ α T (min x α) H t ω} =
      historyPassage ν χ α T x H := by
  rw [calibrated_reference_probability hB H hν hα hχ hT ⟨le_min hx hα, min_le_right _ _⟩]
  by_cases ha : α ≤ x
  · simp only [min_eq_right ha, historyPassage, ite_eq_left ha, le_refl, ↓reduceIte]
  · have he : ((H : ℝ) ≤ 0) ↔ H = 0 := by
      constructor
      · intro hh
        exact Subtype.ext (le_antisymm hh H.coe_nonneg)
      · rintro rfl
        norm_num
    simp only [historyPassage, min_eq_left (le_of_not_ge ha), ite_eq_right ha, he]

theorem historyPassage_reflected {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) {ν χ α T x : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) (hx : 0 ≤ x) (H : ℝ≥0) :
    historyPassage ν χ α T x H = reflectedPassage H (calibratedLength ν χ T α)
      (calibratedTransform ν χ T (min x α)) := by
  have hz := calibrated_entering_range hν hα hχ hT
    (show min x α ∈ Icc 0 α from ⟨le_min hx hα, min_le_right _ _⟩)
  rw [← history_reference_probability hB hν hα hχ hT hx H]
  rw [← reflected_passage_probability (calibratedSource_brownian hB)
    (zeroBrownian_continuous hB) hz.1]
  apply congrArg μ.real
  ext ω
  exact calibratedStopped_hit_iff hν hα hχ hT ⟨le_min hx hα, min_le_right _ _⟩
    H (zeroBrownian hB) (zeroBrownian_continuous hB) ω

theorem historyPassage_floor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B μ) {ν χ α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) {H : ℝ≥0} (hH : 0 < H) :
    0 < calibratedPassage ν χ 0 α 0 H ∧ ∀ T x, 0 ≤ T → 0 ≤ x →
      calibratedPassage ν χ 0 α 0 H ≤ historyPassage ν χ α T x H := by
  obtain ⟨hp, hlo⟩ := calibrated_passage_uniform_floor
    (calibratedSource_brownian hB) (zeroBrownian_continuous hB) hH hν hα hχ
  refine ⟨hp, fun T x hT hx ↦ (hlo T hT).trans ?_⟩
  have hz := (calibrated_entering_range hν hα.le hχ hT
    (show min x α ∈ Icc 0 α from ⟨le_min hx hα.le, min_le_right _ _⟩)).1
  rw [historyPassage_reflected hB hν hα.le hχ hT hx H]
  have hzero : calibratedPassage ν χ T α 0 H =
      reflectedPassage H (calibratedLength ν χ T α) 0 := by
    simp only [reflectedPassage, calibratedPassage, calibrated_transform_zero, mul_zero,
      ite_eq_right (not_le_of_gt (calibrated_length_pos hν hα hχ hT)),
      ite_eq_right (not_le_of_gt (show (0 : ℝ) < H from hH))]
  rw [hzero]
  exact reflected_passage_start_order (calibratedSource_brownian hB)
    (zeroBrownian_continuous hB) le_rfl hz H _

/-- A uniform positive floor excludes every proposed all-delay read whose
limit is zero, without assuming any monotonicity of the history itself. -/
theorem positive_floor_excludes_zero_limit {f : ℝ → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : ∀ t, 0 ≤ t → p ≤ f t) :
    ¬ Tendsto f atTop (𝓝 0) := by
  intro ht
  have he : ∀ᶠ t in atTop, p ≤ f t := (eventually_ge_atTop 0).mono fun t h ↦ hf t h
  have hh : p ≤ (0 : ℝ) := le_of_tendsto_of_tendsto tendsto_const_nhds ht he
  exact (not_le_of_gt hp) hh

end
end MindFormal.A716RecallConsumers
