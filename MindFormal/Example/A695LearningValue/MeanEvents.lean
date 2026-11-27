import MindFormal.Example.A695LearningValue.MeanWorld
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.NativeMean
noncomputable section
open Set MeasureTheory A595Carried
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def winner (side : Bool) : Fin 4 := if side then 1 else 0

/-- Both native clocks have exactly one initially qualifying content. -/
theorem initial_read (noise : ℝ) (side c : Bool) :
    0 ≤ (mind noise).reads.guards c (start side) (winner side) ∧
    ∀ j : Fin 4, j ≠ winner side → (mind noise).reads.guards c (start side) j < 0 := by
  cases c <;> cases side <;> constructor
  all_goals try (intro j hj; fin_cases j; first | exact (hj rfl).elim | skip)
  all_goals
    norm_num [PhysicalNativeReads.guards,physicalReadState,mind,
      A595Carried.Source.withGain,ValueFamily.withDrive,RationalMind.toInstance,
      RationalMind.readMap,linearRead,data,Concept.data,A630GameLearning.Source.data,
      start,winner,mindActivity,mindValue,Fin.sum_univ_two] at *

variable {Ω : Type*} [MeasurableSpace Ω]

theorem first_mark {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side c : Bool) (ω : Ω) (H : ℝ) (hH : 0 ≤ H) :
    (((native hn B hB side ω).native H c).search 0).event=some (0,winner side) := by
  let R := native hn B hB side ω
  have hstate : R.realPath 0=start side := by
    apply Subtype.ext
    exact native_zero hn B hB side ω
  have hg := initial_read noise side c
  have he : R.reads=(mind noise).reads := rfl
  obtain ⟨t,ht,hm⟩ := native_first_certificate ((R.native H c).search 0) (winner side)
    (L:=0) (U:=0) (by rw [(R.native H c).initial_release]) hH
    (fun s hs hlt _ ↦ by rw [(R.native H c).initial_release] at hs;linarith)
    (by rw [hstate,he];exact hg.1)
    (by
      intro s hs j hj hqual
      have hz : s=0 := le_antisymm hs.2 hs.1
      subst s
      rw [hstate,he] at hqual
      exact ((not_le_of_gt (hg.2 j hj)) hqual).elim)
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  exact hm

theorem initial_pulse {noise : ℝ} (hn : 0 < noise)
    (B : EquationGround Ω Sources) (hB : CompletedEquationGround B)
    (side : Bool) (ω : Ω) {t : ℝ} (ht : t ∈ Ico 0 (1 / 5 : ℝ)) :
    (native hn B hB side ω).pulse t=heldMode (some (winner side)) := by
  let R := native hn B hB side ω
  have hf := first_mark hn B hB side true ω t ht.1
  have hp : R.pause true=1 := by
    change ((mind noise).pause true)=1
    norm_num [mind,A595Carried.Source.withGain,ValueFamily.withDrive,
      RationalMind.toInstance,data,Concept.data]
  change nativeFocusPulse (R.native t true) t=_
  apply native_schedule_held_pulse _ _ (m:=1) _ ht.1
  · rw [hp]; norm_num only [Nat.cast_one,one_mul]; linarith [ht.2]
  · intro k hk
    have hk0 : k=0 := by omega
    subst k
    simpa only [R,NNReal.coe_mk,Nat.cast_zero,zero_mul] using hf

end
end MindFormal.A695LearningValue.NativeMean
