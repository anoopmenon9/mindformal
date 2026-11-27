import MindFormal.Tools.A699Shared.CalibratedReference
import MindFormal.Tools.A699Shared.CalibratedProbabilityOrder
import MindFormal.Tools.A699Shared.CalibratedContinuity
import MindFormal.Tools.A699Shared.ReflectedDeadlineOrder
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Zero-start recall with the physical initial-hit and zero-deadline
branches. The positive branch is exactly the evaluated calibrated series. -/
def calibratedRecall (ν χ α T H : ℝ) : ℝ :=
  if α ≤ 0 then 1 else if H ≤ 0 then 0 else calibratedPassage ν χ T α 0 H

theorem calibratedRecall_positive {ν χ α T H : ℝ} (hα : 0 < α) (hH : 0 < H) :
    calibratedRecall ν χ α T H = calibratedPassage ν χ T α 0 H := by
  simp only [calibratedRecall, ite_eq_right (not_le_of_gt hα), ite_eq_right (not_le_of_gt hH)]

theorem calibratedRecall_zero_threshold (ν χ T H : ℝ) : calibratedRecall ν χ 0 T H = 1 := by
  simp [calibratedRecall]

theorem calibratedRecall_zero_deadline {ν χ α T : ℝ} (hα : 0 < α) :
    calibratedRecall ν χ α T 0 = 0 := by
  simp [calibratedRecall, not_le_of_gt hα]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- Same-calibration target order for every nonnegative target, with strict
order exactly in the positive threshold/deadline branch. Together with
target equality this supplies the clipped and insensitive flat cases of
all four RC7 history comparisons; Sol substitutes their proved target maps. -/
theorem calibrated_recall_target_order (hB : IsBrownianReal B μ)
    {ν χ α : ℝ} (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (H : ℝ≥0) :
    MonotoneOn (fun T ↦ calibratedRecall ν χ α T H) (Ici 0) ∧
      (0 < α → 0 < H → StrictMonoOn (fun T ↦ calibratedRecall ν χ α T H) (Ici 0)) := by
  have hs (hap : 0 < α) (hHp : 0 < H) :
      StrictMonoOn (fun T ↦ calibratedRecall ν χ α T H) (Ici 0) := by
    simpa only [calibratedRecall_positive hap (show (0 : ℝ) < H from hHp)] using
      calibrated_passage_target_strictMono (calibratedSource_brownian hB)
        (zeroBrownian_continuous hB) hHp hν hap hχ
  refine ⟨?_, hs⟩
  rcases hα.eq_or_lt with ha | ha
  · subst α
    intro T _ S _ _
    simp only [calibratedRecall_zero_threshold, le_refl]
  · by_cases hH : H = 0
    · subst H
      intro T _ S _ _
      simp only [NNReal.coe_zero, calibratedRecall_zero_deadline ha, le_refl]
    · exact (hs ha (pos_iff_ne_zero.2 hH)).monotoneOn

theorem calibrated_recall_flat_iff (hB : IsBrownianReal B μ)
    {ν χ α S T : ℝ} {H : ℝ≥0} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hH : 0 < H) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    calibratedRecall ν χ α S H = calibratedRecall ν χ α T H ↔ S = T := by
  exact (calibrated_recall_target_order hB hν hα.le hχ H).2 hα hH |>.injOn.eq_iff hS hT

/-- At positive physical threshold, extending the deadline strictly raises
recall, including the comparison from deadline zero. -/
theorem calibrated_recall_deadline_strictMono (hB : IsBrownianReal B μ)
    {ν χ α T : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ T) :
    StrictMono (fun H : ℝ≥0 ↦ calibratedRecall ν χ α T H) := by
  have he (H : ℝ≥0) : calibratedRecall ν χ α T H =
      μ.real (reflectedHit (zeroBrownian hB) (zeroBrownian_continuous hB)
        H (calibratedLength ν χ T α)) := by
    by_cases hH : H = 0
    · subst H
      rw [show ((0 : ℝ≥0) : ℝ) = 0 from rfl, calibratedRecall_zero_deadline hα]
      have hh : reflectedHit (zeroBrownian hB) (zeroBrownian_continuous hB)
          0 (calibratedLength ν χ T α) = ∅ := by
        apply eq_empty_iff_forall_notMem.2
        rintro ω ⟨t, ht, hh⟩
        have ht0 : t = 0 := le_antisymm ht bot_le
        rw [ht0, reflectedBrownianPath_zero (le_refl 0)] at hh
        exact (not_le_of_gt (calibrated_length_pos hν hα hχ hT)) hh
      simp [hh]
    · have hp : 0 < H := pos_iff_ne_zero.2 hH
      rw [calibratedRecall_positive hα (show (0 : ℝ) < H from hp)]
      exact calibrated_zero_start_reflected (calibratedSource_brownian hB)
        (zeroBrownian_continuous hB) hp hν hα hχ hT
  simpa only [he] using reflectedHit_deadline_strictMono (calibratedSource_brownian hB)
    (zeroBrownian_continuous hB) (calibrated_length_pos hν hα hχ hT)

/-- Every retained-history limit may be read by substitution, including a
limit on the clipped zero-target branch. Threshold zero and deadline zero
remain flat and need no series evaluation. -/
theorem calibrated_recall_target_limit {ι : Type*} {f : Filter ι} {T : ι → ℝ}
    {ν χ α Tlim : ℝ} (H : ℝ≥0) (hν : 0 < ν) (hα : 0 ≤ α)
    (hχ : Real.sqrt (2 * ν) * α < χ) (hT : 0 ≤ Tlim)
    (hlim : Tendsto T f (𝓝 Tlim)) :
    Tendsto (fun k ↦ calibratedRecall ν χ α (T k) H) f
      (𝓝 (calibratedRecall ν χ α Tlim H)) := by
  rcases hα.eq_or_lt with ha | ha
  · subst α
    simpa only [calibratedRecall_zero_threshold] using (tendsto_const_nhds (x := (1 : ℝ)))
  · by_cases hH : H = 0
    · subst H
      simpa only [NNReal.coe_zero, calibratedRecall_zero_deadline ha] using
        (tendsto_const_nhds (x := (0 : ℝ)))
    · have hp : (0 : ℝ) < H := show 0 < H from pos_iff_ne_zero.2 hH
      simpa only [calibratedRecall_positive ha hp] using
        calibrated_passage_target_limit hν ha hχ hT hp hlim (x₀ := 0)

end
end MindFormal.A699Shared
