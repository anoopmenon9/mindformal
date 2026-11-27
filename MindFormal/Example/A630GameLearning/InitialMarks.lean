import MindFormal.Example.A630GameLearning.Native
import MindFormal.Example.A630GameLearning.ReadBounds
import MindFormal.Run.A630GameLearning.ClockHistory
import MindFormal.Run.A678NativeEncounter.Events

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630GameLearning.Source
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_read {epsilon z : ℝ} (he : epsilon∈Ioc (0:ℝ) (1/10000000))
    (hz : z∈Icc (-(1/10):ℝ) (1/10)) (a : Fin 2) :
    0 ≤ (mind a epsilon).reads.guards false (physicalRetract (start z)) 0 ∧
    ∀ j : Fin 4,j≠0 → 0≤(mind a epsilon).reads.guards false (physicalRetract (start z)) j →
      (mind a epsilon).reads.scores false (physicalRetract (start z)) j <
        (mind a epsilon).reads.scores false (physicalRetract (start z)) 0 := by
  have hp := start_physical hz
  have hεz := mul_le_mul_of_nonneg_left hz.2 he.1.le
  have hp0 := presence_bounds hz 0
  constructor
  · rw [action_guard _ _ _ hp]
    norm_num [start,mindActivity,mindValue,Comparison.entering]
    nlinarith [mul_nonneg he.1.le (le_trans (by norm_num) hp0.1)]
  · intro j hj hq
    rw [action_guard _ _ _ hp] at hq
    rw [action_score _ _ _ hp,action_score _ _ _ hp]
    fin_cases j
    · exact (hj rfl).elim
    · norm_num [start,mindActivity,mindValue,Comparison.entering,Comparison.presence] at *
      nlinarith [he.2]
    · norm_num at hq
    · norm_num at hq

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon z : ℝ} {he : 0<epsilon} {hz : z∈Icc (-(1/10):ℝ) (1/10)}
    {B : GroupSources→ℝ≥0→Ω→ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ:=μ) (ℱ:=ℱ) he hz) hB}
    (L : r.Regulator)

include L in
theorem initial_marks (he' : epsilon≤1/10000000) :
    ∀ᵐ ω ∂μ,∀ a,(r.records 1 ω a false).val.val 0=(0,Sum.inl 0) := by
  filter_upwards [r.initial] with ω h0 a
  let E := complete L
  have hmember : E.observed.member a=mind a epsilon := rfl
  have hs0 : E.observed.path a 0 ω=start z := h0 a
  have hguard : E.observed.nativeGuard 1 ω a false 0 =
      (mind a epsilon).reads.guards false (physicalRetract (start z)) := by
    rw [A678NativeEncounter.guard_at E 1 ω a false (by norm_num : (0:ℝ)∈Icc 0 (1:ℝ))]
    rw [hmember]
    simpa only [Real.toNNReal_zero] using congrArg
      (fun s ↦ (mind a epsilon).reads.guards false (physicalRetract s)) hs0
  have hscore : E.observed.nativeScore 1 ω a false 0 =
      (mind a epsilon).reads.scores false (physicalRetract (start z)) := by
    rw [A678NativeEncounter.score_at E 1 ω a false (by norm_num : (0:ℝ)∈Icc 0 (1:ℝ))]
    rw [hmember]
    simpa only [Real.toNNReal_zero] using congrArg
      (fun s ↦ (mind a epsilon).reads.scores false (physicalRetract s)) hs0
  have hread := initial_read ⟨he,he'⟩ hz a
  have hm : E.observed.RaceMargin 1 ω a false 0 0 0 0 := {
    released := by rw [A678NativeEncounter.release_zero]; exact le_rfl
    deadline := by norm_num
    before := by
      intro t ht hlt
      rw [A678NativeEncounter.release_zero] at ht
      exact False.elim (by change 0≤t at ht;linarith)
    qualifies := by rw [hguard];exact hread.1
    dominates := by
      intro t ht j hj hq
      have ht0 : t=0 := le_antisymm ht.2 ht.1
      subst t
      rw [hguard] at hq ⊢
      rw [hscore]
      exact ⟨hread.1,hread.2 j hj hq⟩ }
  obtain ⟨t,ht,hm⟩ := hm.native_mark
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  rw [ht0] at hm
  exact hm

include L in
theorem past_initial (ω : Ω)
    (h0 : ∀ a,(r.records 1 ω a false).val.val 0=(0,Sum.inl 0))
    {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) (a : Fin 2) (k : ℕ) :
    (actionPast t (r.records 1 ω a false).val).val k=
      if k=0 then (0,Sum.inl 0) else emptyActionSlot (Fin 4) := by
  exact past_singleton (complete L).observed 1 ω a (by norm_num [complete,
    A678NativeEncounter.Prepared.complete,PrimitiveGroup.NativeContinuation.Regulator.observed,
    group,mind,withFunctions,RationalMind.toInstance,groupData,data]) (h0 a) ht k

end
end MindFormal.A630GameLearning.Source
