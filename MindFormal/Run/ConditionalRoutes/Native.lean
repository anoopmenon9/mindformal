import MindFormal.Run.NativeWindow
import MindFormal.Run.SupportRecords
import MindFormal.Run.NativeRecordSpace

set_option linter.style.header false

/-! Native response windows retain the complete earlier schedule and its
refractory clocks. No response event or probability is an input. -/
namespace MindFormal.ConditionalRoutes
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A persistent sole eligible answer is actually recorded in a window
at least one pause long, regardless of the preceding native records. -/
theorem native_answer_in_window {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H pause L U : ℝ} (S : NativeSchedule g f H pause)
    (hL : 0 ≤ L) (hspan : L + pause ≤ U) (hU : U ≤ H)
    (w : Fin N) (hw : ∀ t ∈ Icc L U, 0 ≤ g t w)
    (hrivals : ∀ t ∈ Icc L U, ∀ i, i ≠ w → g t i < 0) :
    ∃ k t, t ∈ Icc L U ∧ (S.search k).event = some (t,w) := by
  obtain ⟨k,t,i,ht,he⟩ := native_event_in_window S hL hspan hU w hw
  have hg := (S.search k).attained t i he |>.2.2
  have hi : i = w := by
    by_contra hne
    exact (not_lt_of_ge hg) (hrivals t ht i hne)
  subst i
  exact ⟨k,t,ht,he⟩

/-- A strict guard bound excludes every endorsement in the entire
declared response interval, including all earlier releases and score ties. -/
theorem native_answer_excluded {N : ℕ} {g f : ℝ → Fin N → ℝ}
    {H pause L U : ℝ} (S : NativeSchedule g f H pause) (w : Fin N)
    (hw : ∀ t ∈ Icc L U, g t w < 0) :
    ∀ k t, t ∈ Icc L U → (S.search k).event ≠ some (t,w) := by
  intro k t ht he
  exact (not_lt_of_ge ((S.search k).attained t w he).2.2) (hw t ht)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The actual output record contains this answer during the response
window. The time of an absent slot cannot create an answer. -/
def answerEvent (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (L U : ℝ) (w : Fin N) : Set Ω :=
  {ω | ∃ k, (E.supportRecord H false k ω).1 ∈ Icc L U ∧
    (E.supportRecord H false k ω).2 = Sum.inl w}

theorem answerEvent_measurable (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (L U : ℝ) (w : Fin N) :
    MeasurableSet (answerEvent E H L U w) := by
  unfold answerEvent
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  exact (measurableSet_Icc.preimage (E.support_record_measurable H false k).fst).inter
    ((measurableSet_singleton (Sum.inl w)).preimage
      (E.support_record_measurable H false k).snd)

theorem answerEvent_iff_native (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (L U : ℝ) (w : Fin N) (ω : Ω) :
    ω ∈ answerEvent E H L U w ↔ ∃ k t, t ∈ Icc L U ∧
      (((E.supportHistory ω).native H false).search k).event = some (t,w) := by
  constructor
  · rintro ⟨k,ht,hw⟩
    refine ⟨k,(E.supportRecord H false k ω).1,ht,?_⟩
    apply (E.support_record_event_iff H false k ω _ w).mp
    exact Prod.ext rfl hw
  · rintro ⟨k,t,ht,he⟩
    have hr := (E.support_record_event_iff H false k ω t w).mpr he
    refine ⟨k,?_,congrArg Prod.snd hr⟩
    simpa only [hr] using ht

end
end MindFormal.ConditionalRoutes
