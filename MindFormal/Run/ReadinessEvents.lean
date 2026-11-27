import MindFormal.Run.Readiness
import MindFormal.Tools.CarrierReads

set_option linter.style.header false

namespace MindFormal.Readiness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem activity_continuous (E : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) :
    Continuous (fun t : ℝ≥0 ↦ (E.supportHistory ω).x t i) := by
  change Continuous (fun t : ℝ≥0 ↦ (E.supportHistory ω).state t (.inr (.inl i)))
  exact ((continuous_apply _).comp (E.supportHistory ω).state.continuous).comp
    continuous_subtype_val

theorem activity_adapted (E : StateExperiment Ω N n T Λ J) (i : Fin N) :
    StronglyAdapted E.ground.filtration (fun t ω ↦ (E.supportHistory ω).x t i) := by
  intro t
  have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t
  have hx : Measurable[E.ground.filtration t] (fun ω ↦
      ((E.supportHistory ω).path t).val (.inr (.inl i))) :=
    (measurable_pi_apply _).comp (measurable_subtype_coe.comp hm)
  convert hx.stronglyMeasurable using 1
  funext ω
  simp [PhysicalGlobalData.x, PhysicalGlobalData.state, PhysicalGlobalData.realPath,
    mindActivity]

/-- RD1.1/6.1: the shared concurrent read on a continuous activity path
is measurable. Fixed-time activity measurability suffices, by the existing
closed-level hitting argument; no maximum or stopping conclusion is assumed. -/
theorem understandingRead_measurable (x : Ω → ℝ → Fin N → ℝ)
    (Q : Instrument N) (bar clearance : ℝ) (onset H : ℝ≥0)
    (hm : ∀ (t : ℝ≥0) i, Measurable (fun ω ↦ x ω t i))
    (hc : ∀ ω i, Continuous (fun t : ℝ≥0 ↦ x ω t i)) :
    MeasurableSet {ω | understandingRead (x ω) Q bar clearance onset H} := by
  let g : ℝ≥0 → Ω → Q → ℝ := fun t ω q ↦ min (x ω t q.val.1) (x ω t q.val.2.1) -
    (bar + clearance)
  have hg : ∀ ω q, Continuous (fun t : ℝ≥0 ↦ g t ω q) := fun ω q ↦
    ((hc ω q.val.1).min (hc ω q.val.2.1)).sub continuous_const
  have hs : IsStoppingTime (⊤ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
      (nativeTime g (fun _ ↦ (onset : WithTop ℝ≥0))) :=
    isStoppingTime_nativeTime (fun q t ↦
      (((hm t q.val.1).min (hm t q.val.2.1)).sub measurable_const).stronglyMeasurable)
      hg (isStoppingTime_const _ _)
  have he : {ω | understandingRead (x ω) Q bar clearance onset H} =
      {ω | nativeTime g (fun _ ↦ (onset : WithTop ℝ≥0)) ω ≤ H} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, nativeTime_le_iff (hg ω) H]
    simp only [understandingRead, WithTop.coe_le_coe, g, sub_nonneg, le_min_iff,
      Subtype.exists]
    constructor
    · rintro ⟨t,ht,q,hq,hc,hi⟩
      exact ⟨⟨t,onset.property.trans ht.1⟩,ht.2,ht.1,q,hq,hc,hi⟩
    · rintro ⟨t,ht,ho,q,hq,hc,hi⟩
      exact ⟨t,⟨ho,ht⟩,q,hq,hc,hi⟩
  rw [he]
  exact hs H

/-- RD6.1: the first concurrent interpretation at or after onset. -/
def understandingTimeFrom (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (q : Q) ↦ min ((E.supportHistory ω).x t q.val.1)
    ((E.supportHistory ω).x t q.val.2.1) - (bar + clearance)) (fun ω ↦ τ ω)

/-- The first simultaneous calibrated cue/implication read, infinity if
there is no such read. The finite carrier list may be empty. -/
def understandingTime (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) : Ω → WithTop ℝ≥0 :=
  understandingTimeFrom E Q bar clearance (fun _ ↦ 0)

/-- RD6.1: interpretation after a stopping onset is itself a stopping
time, for every admitted mind on its own noise at the ordinary floor. -/
theorem understandingFrom_stopping_time_own_floor
    (E : StateExperiment Ω N n T Λ J) (Q : Instrument N) (bar clearance : ℝ)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime E.ground.filtration (understandingTimeFrom E Q bar clearance τ) := by
  apply isStoppingTime_nativeTime
  · intro q t
    have h1 : Measurable[E.ground.filtration t]
        (fun ω ↦ (E.supportHistory ω).x t q.val.1) := (activity_adapted E q.val.1 t).measurable
    have h2 : Measurable[E.ground.filtration t]
        (fun ω ↦ (E.supportHistory ω).x t q.val.2.1) := (activity_adapted E q.val.2.1 t).measurable
    exact ((h1.min h2).sub measurable_const).stronglyMeasurable
  · intro ω q
    exact ((activity_continuous E ω q.val.1).min
      (activity_continuous E ω q.val.2.1)).sub continuous_const
  · exact hτ

/-- RD1.1's simultaneous understanding time is a stopping time on the
mind's actual common filtration, derived from native adapted activities. -/
theorem understanding_stopping_time_own_floor_corner
    (E : StateExperiment Ω N n T Λ J) (Q : Instrument N) (bar clearance : ℝ) :
    IsStoppingTime E.ground.filtration (understandingTime E Q bar clearance) :=
  understandingFrom_stopping_time_own_floor E Q bar clearance (isStoppingTime_const _ 0)

theorem understandingFrom_time_le_iff (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H : ℝ≥0) (ω : Ω) :
    understandingTimeFrom E Q bar clearance τ ω ≤ H ↔
      ω ∈ understoodFrom E Q bar clearance τ H := by
  unfold understandingTimeFrom
  rw [nativeTime_le_iff (fun q ↦ ((activity_continuous E ω q.val.1).min
    (activity_continuous E ω q.val.2.1)).sub continuous_const) H]
  simp only [WithTop.coe_le_coe, sub_nonneg, le_min_iff, Subtype.exists,
    understoodFrom, understandingRead, mem_ofPred_eq]
  constructor
  · rintro ⟨t,ht,ho,q,hq,hcue,himp⟩
    exact ⟨t,⟨ho,ht⟩,q,hq,hcue,himp⟩
  · rintro ⟨t,ht,q,hq,hcue,himp⟩
    exact ⟨⟨t,(τ ω).coe_nonneg.trans ht.1⟩,ht.2,ht.1,q,hq,hcue,himp⟩

theorem understanding_time_le_iff (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) (ω : Ω) :
    understandingTime E Q bar clearance ω ≤ H ↔ ω ∈ understood E Q bar clearance H :=
  understandingFrom_time_le_iff E Q bar clearance (fun _ ↦ 0) H ω

/-- A false-understanding probability is the probability of a measurable
stopped read, including in the matched control. -/
theorem understood_measurable (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) : MeasurableSet (understood E Q bar clearance H) := by
  have he : understood E Q bar clearance H =
      {ω | understandingTime E Q bar clearance ω ≤ H} := by
    ext ω
    exact (understanding_time_le_iff E Q bar clearance H ω).symm
  rw [he]
  exact E.ground.filtration.le H _
    (understanding_stopping_time_own_floor_corner E Q bar clearance H)

/-- RD1.1: the first notice, with infinity for no carrier hit. -/
def noticeTime (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) : Ω → WithTop ℝ≥0 :=
  nativeTime (fun t ω (q : Q) ↦ (E.supportHistory ω).x t q.val.1 - (bar+clearance))
    (fun _ ↦ 0)

/-- RD1.1: notice is a stopping time on every admitted own-noise run. -/
theorem notice_stopping_time_own_floor (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) :
    IsStoppingTime E.ground.filtration (noticeTime E Q bar clearance) := by
  apply isStoppingTime_nativeTime
  · intro q t
    exact (activity_adapted E q.val.1 t).sub stronglyMeasurable_const
  · intro ω q
    exact (activity_continuous E ω q.val.1).sub continuous_const
  · exact isStoppingTime_const _ 0

theorem notice_time_le_iff (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) (ω : Ω) :
    noticeTime E Q bar clearance ω ≤ H ↔ ω ∈ noticed E Q bar clearance H := by
  unfold noticeTime
  rw [nativeTime_le_iff (fun q ↦ (activity_continuous E ω q.val.1).sub continuous_const) H]
  simp only [zero_le, true_and, sub_nonneg, Subtype.exists,
    noticed, noticeRead, mem_ofPred_eq]
  constructor
  · rintro ⟨t,ht,q,hq,hc⟩
    exact ⟨t,⟨t.property,ht⟩,q,hq,hc⟩
  · rintro ⟨t,ht,q,hq,hc⟩
    exact ⟨⟨t,ht.1⟩,ht.2,q,hq,hc⟩

/-- RD1.1: each finite notice/understanding infimum is attained at the
claimed time, including time zero and equality at the bar. -/
theorem continuous_read_attained (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) (ω : Ω) (t : ℝ≥0) :
    (noticeTime E Q bar clearance ω = t →
      ∃ q ∈ Q, bar+clearance ≤ (E.supportHistory ω).x t q.1) ∧
    (understandingTime E Q bar clearance ω = t → ∃ q ∈ Q,
      bar+clearance ≤ (E.supportHistory ω).x t q.1 ∧
      bar+clearance ≤ (E.supportHistory ω).x t q.2.1) := by
  constructor
  · intro ht
    obtain ⟨q,hq⟩ := nativeTime_attained
      (fun q : Q ↦ (activity_continuous E ω q.val.1).sub continuous_const) ht
    exact ⟨q.val,q.property,sub_nonneg.mp hq⟩
  · intro ht
    change nativeTime (fun s ω (q : Q) ↦ min ((E.supportHistory ω).x s q.val.1)
      ((E.supportHistory ω).x s q.val.2.1) - (bar+clearance)) (fun _ ↦ 0) ω = t at ht
    obtain ⟨q,hq⟩ := nativeTime_attained (fun q : Q ↦
      ((activity_continuous E ω q.val.1).min
        (activity_continuous E ω q.val.2.1)).sub continuous_const) ht
    exact ⟨q.val,q.property,le_min_iff.mp (sub_nonneg.mp hq)⟩

end
end MindFormal.Readiness
