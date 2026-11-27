import MindFormal.Example.CompanionExchange.MeanSupportClosedData
import MindFormal.Example.CompanionExchange.MeanSupportFixed

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange.MeanSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {singular : Bool} {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (group singular) hB}

theorem horizon_processPath (L : r.Regulator) (H : ℝ≥0) (ω : Ω) :
    processPath (r.continuous ()) H ω = nativeHorizon L H ω := by
  ext t c
  change r.path () (t : ℝ).toNNReal ω c = r.path () ⟨t, t.property.1⟩ ω c
  have ht : (t : ℝ).toNNReal = (⟨t, t.property.1⟩ : ℝ≥0) := by
    ext
    exact Real.coe_toNNReal _ t.property.1
  rw [ht]

/-- Removing only the value coordinates preserves the complete native
focus history. The entering release is zero; every later search and tie
is handled by the installed native-history uniqueness theorem. -/
theorem focus_record_projected (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    (w : SubsystemBank) :
    (r.records H ω () true).val = nativeActionHistory
      ((closedData H w).observe (retractPath (erasePath (nativeHorizon L H ω))) true) := by
  change nativeActionHistory (carriedPathSchedule (mind singular).reads
    (mind singular).pause (admitted singular).pause_positive (fun _ ↦ 0) H.coe_nonneg
    (processPath (r.continuous ()) H ω) true) = _
  rw [horizon_processPath L H ω]
  symm
  apply native_history_order_eq
  · intro u hu j
    change 0 ≤ min ((closedData H w).guard true
        ((retractPath (erasePath (nativeHorizon L H ω))).IccExtend H.coe_nonneg u) j)
        (u - 0) ↔ _
    simp only [le_min_iff, sub_zero, and_iff_left hu.1]
  · intro u hu j k
    rfl
  · rfl

theorem native_mode_projected (L : r.Regulator) (H : ℝ≥0) (ω : Ω)
    (w : SubsystemBank) {s : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) :
    r.rawMode s.toNNReal ω () = historyPulse ((closedData H w).pause true)
      (nativeActionHistory ((closedData H w).observe
        (retractPath (erasePath (nativeHorizon L H ω))) true)) s := by
  rw [r.rawMode_horizon (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
  funext i
  change max (if (s.toNNReal : ℝ) < 0 then 1 else 0)
    (historyPulse 1 (r.records H ω () true).val (s.toNNReal : ℝ) i) = _
  rw [Real.coe_toNNReal _ hs.1, ite_eq_right (not_lt.mpr hs.1), focus_record_projected L H ω w]
  change max 0 (historyPulse 1 (nativeActionHistory ((closedData H w).observe
    (retractPath (erasePath (nativeHorizon L H ω))) true)) s i) =
      historyPulse 1 (nativeActionHistory ((closedData H w).observe
        (retractPath (erasePath (nativeHorizon L H ω))) true)) s i
  have hb := historyPulse_binary 1
    (nativeActionHistory ((closedData H w).observe
      (retractPath (erasePath (nativeHorizon L H ω))) true)) s i
  rcases hb with hb | hb
  · rw [hb]
    norm_num
  · rw [Set.mem_singleton_iff] at hb
    rw [hb]
    norm_num

end
end MindFormal.CompanionExchange.MeanSupport
