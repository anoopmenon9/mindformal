import MindFormal.Run.GivenCompleteHistory.Read
import MindFormal.Run.ReadinessAnswer
set_option linter.style.header false

namespace MindFormal.GivenCompleteHistory
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J) (a : A)

def noticeTime (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (τ : Ω → ℝ≥0) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (q : Q) ↦ activity r a t ω q.val.1 - (bar + clearance))
    (fun ω ↦ (τ ω : WithTop ℝ≥0))

def understandingTime (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (τ : Ω → ℝ≥0) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (q : Q) ↦ min (activity r a t ω q.val.1)
    (activity r a t ω q.val.2.1) - (bar + clearance)) (fun ω ↦ τ ω)

theorem notice_stopping (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime ℱ (noticeTime r a Q bar clearance τ) := by
  apply isStoppingTime_nativeTime
  · intro q t
    exact (activity_adapted r a q.val.1 t).sub stronglyMeasurable_const
  · intro ω q
    exact (activity_continuous r a ω q.val.1).sub continuous_const
  · exact hτ

theorem notice_le (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (τ : Ω → ℝ≥0) (H : ℝ≥0) (ω : Ω) :
    noticeTime r a Q bar clearance τ ω ≤ H ↔ ∃ t : ℝ≥0,
      τ ω ≤ t ∧ t ≤ H ∧ ∃ q ∈ Q, bar + clearance ≤ activity r a t ω q.1 := by
  rw [noticeTime, nativeTime_le_iff
    (fun q ↦ (activity_continuous r a ω q.val.1).sub continuous_const) H]
  simp only [WithTop.coe_le_coe, sub_nonneg, Subtype.exists]
  constructor <;> rintro ⟨t, h1, h2, q, hq, h⟩ <;> exact ⟨t, h2, h1, q, hq, h⟩

theorem notice_no_hit (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (τ : Ω → ℝ≥0) (ω : Ω) :
    noticeTime r a Q bar clearance τ ω = ⊤ ↔
      ∀ t : ℝ≥0, τ ω ≤ t → ∀ q ∈ Q, activity r a t ω q.1 < bar + clearance := by
  constructor
  · intro h t ht q hq
    by_contra hn
    have hh := (notice_le r a Q bar clearance τ t ω).mpr
      ⟨t, ht, le_rfl, q, hq, le_of_not_gt hn⟩
    simp only [h, WithTop.not_top_le_coe] at hh
  · intro h
    by_contra hn
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hn
    obtain ⟨s, hs, _, q, hq, hh⟩ := (notice_le r a Q bar clearance τ t ω).mp ht.ge
    exact (not_le_of_gt (h s hs q hq)) hh

theorem understanding_stopping (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime ℱ (understandingTime r a Q bar clearance τ) := by
  apply isStoppingTime_nativeTime
  · intro q t
    exact (((activity_adapted r a q.val.1 t).measurable.min
      (activity_adapted r a q.val.2.1 t).measurable).sub
        measurable_const).stronglyMeasurable
  · intro ω q
    exact ((activity_continuous r a ω q.val.1).min
      (activity_continuous r a ω q.val.2.1)).sub continuous_const
  · exact hτ

/-- A timely actual answer, read from the original native action records.
The countable union only selects a record horizon containing the mark;
prefix compatibility identifies it as the same act on every larger horizon. -/
def answeredBy (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (τ deadline : Ω → ℝ≥0) : Set Ω :=
  {ω | ∃ m : ℕ, Readiness.answerRead (fun t i ↦ activity r a t.toNNReal ω i)
    (r.windowCode ω m a false) Q bar clearance (τ ω) (deadline ω)}

theorem activity_joint_measurable (i : Fin (N a)) :
    Measurable (fun p : Ω × ℝ ↦ activity r a p.2.toNNReal p.1 i) := by
  have hp : Measurable (fun ω ↦ r.pathCode ω a) :=
    (measurable_pi_apply a).comp r.measurable_pathCode
  have he := continuous_eval.measurable.comp
    ((hp.comp measurable_fst).prodMk measurable_snd.real_toNNReal)
  exact (measurable_pi_apply (.inr (.inl i))).comp he

theorem answeredBy_measurable (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    {τ deadline : Ω → ℝ≥0} (hτ : Measurable τ) (hd : Measurable deadline) :
    MeasurableSet (answeredBy r a Q bar clearance τ deadline) := by
  have he : answeredBy r a Q bar clearance τ deadline =
      ⋃ m : ℕ, {ω | Readiness.answerRead
    (fun t i ↦ activity r a t.toNNReal ω i) (r.windowCode ω m a false) Q
      bar clearance (τ ω) (deadline ω)} := by ext ω; simp [answeredBy]
  rw [he]
  apply MeasurableSet.iUnion
  intro m
  apply Readiness.answerRead_measurable
  · exact activity_joint_measurable r a
  · intro k
    exact (measurable_pi_apply k).comp ((measurable_pi_apply false).comp
      ((measurable_pi_apply a).comp ((measurable_pi_apply m).comp r.measurable_windowCode)))
  · exact hτ.coe_nnreal_real
  · exact hd.coe_nnreal_real

end
end MindFormal.GivenCompleteHistory
