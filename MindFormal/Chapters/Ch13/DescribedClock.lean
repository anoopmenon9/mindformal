import MindFormal.Run.NativePrompt
import MindFormal.Chapters.Ch03.InitialRatingRun
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Slot zero begins at preparation; every later cut is the preceding
act's attained return on the same native history. -/
def queryCut (E : StateExperiment Ω N n T Λ J) (k : ℕ) : Ω → WithTop ℝ≥0 :=
  if k=0 then fun _ ↦ 0 else E.nativePrompt (k-1) 0

def queryCutValue (E : StateExperiment Ω N n T Λ J) (k : ℕ) : Ω → ℝ≥0 :=
  if k=0 then fun _ ↦ 0 else E.nativePromptValue (k-1) 0

def queryPause (E : StateExperiment Ω N n T Λ J) (k : ℕ) : ℝ :=
  if k=0 then 0 else E.own.data.toPhysicalNoiseData.pause false

theorem queryCut_stopping (E : StateExperiment Ω N n T Λ J) (k : ℕ) :
    IsStoppingTime E.ground.filtration (queryCut E k) := by
  by_cases hk : k=0
  · simp only [queryCut,hk,ite_true]
    exact isStoppingTime_const _ _
  · simp only [queryCut,hk,ite_false]
    exact E.isStoppingTime_nativePrompt (k-1) 0

/-- Native record identification derives the next attained cut, its real
representative and its remaining refractory release. No clock or stopping
property is supplied by a comparison application. -/
theorem queryCut_next (E : StateExperiment Ω N n T Λ J) (endTime : ℝ≥0)
    (k : ℕ) {ω : Ω} {t : ℝ} {w : Fin N}
    (he : E.supportRecord endTime false k ω=(t,Sum.inl w)) :
    0 ≤ t ∧ queryCutValue E (k+1) ω=t.toNNReal ∧
      queryCut E (k+1) ω=(t.toNNReal : WithTop ℝ≥0) ∧
      ((E.supportHistory ω).native endTime false).release (k+1)=
        t+queryPause E (k+1) := by
  have hs := (E.support_record_event_iff endTime false k ω t w).mp he
  have hg := native_event_global (E.supportHistory ω) endTime false k hs
  have ht : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg k)
    ((E.supportHistory ω).native endTime false).positive_pause.le).trans
      (native_event_time_lower ((E.supportHistory ω).native endTime false) k t w hs)
  have hv : queryCutValue E (k+1) ω=t.toNNReal := by
    simp [queryCutValue,StateExperiment.nativePromptValue,hg]
  have hp := E.nativePrompt_eq_value_of_label k 0
    (show ((E.supportHistory ω).event false k).map Prod.snd=some w by rw [hg]; rfl)
  refine ⟨ht,hv,?_,?_⟩
  · simpa only [queryCut,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,
      Nat.add_sub_cancel,queryCutValue] using hp.trans (congrArg (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0))
        (by simpa only [queryCutValue,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,
          Nat.add_sub_cancel] using hv))
  · change ((E.supportHistory ω).native endTime false).release (k+1)=
      t+E.own.data.toPhysicalNoiseData.pause false
    exact ((E.supportHistory ω).native endTime false).next_release k t w hs

end
end MindFormal.DescribedChoice
