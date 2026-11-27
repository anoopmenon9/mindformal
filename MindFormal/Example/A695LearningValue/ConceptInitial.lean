import MindFormal.Example.A695LearningValue.ConceptNative
import MindFormal.Run.A678NativeEncounter.Events

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Concept
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

set_option maxHeartbeats 800000 in
-- The two races and four contents are evaluated directly at both initial states.
theorem initial_read (noise : ℝ) (side : Fin 2) (c : Bool) :
    0 ≤ (mind noise).reads.guards c (physicalRetract (start side)) 0 ∧
    ∀ j : Fin 4, j ≠ 0 → (mind noise).reads.guards c (physicalRetract (start side)) j < 0 := by
  cases c <;> fin_cases side <;> constructor
  all_goals try (intro j hj; fin_cases j; exact (hj rfl).elim)
  all_goals
    norm_num [PhysicalNativeReads.guards, physicalReadState,
      physicalRetract_of_physical (start_physical _), mind,
      A595Carried.Source.withGain, withResidue, withDrive, RationalMind.toInstance,
      RationalMind.readMap, linearRead, data, A630GameLearning.Source.data, start, mindActivity, mindValue,
      Fin.sum_univ_two]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {noise : ℝ} {hn : 0 < noise} {side : Fin 2}
    {B : Sources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) hn side) hB}
    (L : r.Regulator)

include L in
theorem initial_marks : ∀ᵐ ω ∂μ, ∀ a c,
    (r.records 1 ω a c).val.val 0 = (0, Sum.inl 0) := by
  filter_upwards [r.initial] with ω h0 a c
  let E := complete L
  have hmember : E.observed.member a = mind noise := rfl
  have hs0 : E.observed.path a 0 ω = start side := h0 a
  have hguard : E.observed.nativeGuard 1 ω a c 0 =
      (mind noise).reads.guards c (physicalRetract (start side)) := by
    rw [A678NativeEncounter.guard_at E 1 ω a c (by norm_num : (0 : ℝ) ∈ Icc 0 (1 : ℝ))]
    rw [hmember]
    simpa only [Real.toNNReal_zero] using congrArg
      (fun s ↦ (mind noise).reads.guards c (physicalRetract s)) hs0
  have hread := initial_read noise side c
  have hm : E.observed.RaceMargin 1 ω a c 0 0 0 0 := {
    released := by rw [A678NativeEncounter.release_zero]; exact le_rfl
    deadline := by norm_num
    before := by
      intro t ht hlt
      rw [A678NativeEncounter.release_zero] at ht
      exact False.elim (by change 0 ≤ t at ht; linarith)
    qualifies := by rw [hguard]; exact hread.1
    dominates := by
      intro t ht j hj hq
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      rw [hguard] at hq
      exact ((not_le_of_gt (hread.2 j hj)) hq).elim }
  obtain ⟨t, ht, hm⟩ := hm.native_mark
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  rw [ht0] at hm
  exact hm

omit [ℱ.IsRightContinuous] in
theorem initial_pulse (ω : Ω)
    (hmark : ∀ a c, (r.records 1 ω a c).val.val 0 = (0, Sum.inl 0))
    {t : ℝ≥0} (ht : (t : ℝ) ≤ 1 / 8) (a : Fin 2) : r.rawMode t ω a 0 = 1 := by
  rw [r.rawMode_horizon (show t ≤ (1 : ℝ≥0) by exact_mod_cast ht.trans (by norm_num)) ω]
  norm_num only [group, mind, A595Carried.Source.withGain, withResidue, withDrive,
    RationalMind.toInstance, data, ite_true, Rat.cast_one]
  change residualPulse (fun _ ↦ 0) 1 (r.records 1 ω a true).val t 0 = 1
  rw [residualPulse_expired _ _ _ _ _ t.coe_nonneg]
  unfold historyPulse
  rw [ite_eq_left (show ∃ k, ((r.records 1 ω a true).val.val k).2 = Sum.inl 0 ∧
    ((r.records 1 ω a true).val.val k).1 ≤ (t : ℝ) ∧
    (t : ℝ) < ((r.records 1 ω a true).val.val k).1 + 1 from
      ⟨0, by rw [hmark], by rw [hmark]; exact t.coe_nonneg,
        by rw [hmark]; dsimp only; linarith⟩)]

end
end MindFormal.A695LearningValue.Concept
