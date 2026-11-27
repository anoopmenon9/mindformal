import MindFormal.Run.ReadinessEvents
import MindFormal.Run.NativeRecordSpace

set_option linter.style.header false

namespace MindFormal.Readiness
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- RD1.1's one answer read is a countable union over the instrument's
triples and the given record's slots. This identity has no path regularity
premise and retains both endpoints of the declared window. -/
theorem answerRead_iff_slots (x : ℝ → Fin N → ℝ)
    (record : ℕ → ActionSlot (Fin N)) (Q : Instrument N)
    (bar clearance onset deadline : ℝ) :
    answerRead x record Q bar clearance onset deadline ↔
      ∃ q ∈ Q, ∃ k, (record k).2 = Sum.inl q.2.2 ∧
        (record k).1 ∈ Icc onset deadline ∧
        bar + clearance ≤ x (record k).1 q.1 ∧
        bar + clearance ≤ x (record k).1 q.2.1 := by
  constructor
  · rintro ⟨t,ht,q,hq,hc,hi,k,hk⟩
    exact ⟨q,hq,k,by rw [hk],by simpa [hk] using ht,
      by simpa [hk] using hc,by simpa [hk] using hi⟩
  · rintro ⟨q,hq,k,hk,ht,hc,hi⟩
    exact ⟨(record k).1,ht,q,hq,hc,hi,k,Prod.ext rfl hk⟩

/-- RD1.1/6.1: the shared answer test is measurable for a jointly
measurable activity read and measurable timed record and window. Native
applications must derive these properties from their constructed paths. -/
theorem answerRead_measurable (x : Ω → ℝ → Fin N → ℝ)
    (record : Ω → ℕ → ActionSlot (Fin N)) (Q : Instrument N)
    (bar clearance : ℝ) (onset deadline : Ω → ℝ)
    (hx : ∀ i, Measurable (fun p : Ω × ℝ ↦ x p.1 p.2 i))
    (hr : ∀ k, Measurable (fun ω ↦ record ω k))
    (ho : Measurable onset) (hd : Measurable deadline) :
    MeasurableSet {ω | answerRead (x ω) (record ω) Q bar clearance
      (onset ω) (deadline ω)} := by
  have he : {ω | answerRead (x ω) (record ω) Q bar clearance (onset ω) (deadline ω)} =
      ⋃ q : Q, ⋃ k : ℕ, {ω | (record ω k).2 = Sum.inl q.val.2.2 ∧
        (record ω k).1 ∈ Icc (onset ω) (deadline ω) ∧
        bar + clearance ≤ x ω (record ω k).1 q.val.1 ∧
        bar + clearance ≤ x ω (record ω k).1 q.val.2.1} := by
    ext ω
    simp only [mem_ofPred_eq, answerRead_iff_slots, mem_iUnion, Subtype.exists]
    constructor <;> rintro ⟨q,hq,k,h⟩ <;> exact ⟨q,hq,k,h⟩
  rw [he]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun k ↦ ?_
  exact (measurableSet_eq_fun (hr k).snd measurable_const).inter
    (((measurableSet_le ho (hr k).fst).inter (measurableSet_le (hr k).fst hd)).inter
      ((measurableSet_le measurable_const ((hx q.val.1).comp
        (measurable_id.prodMk (hr k).fst))).inter
       (measurableSet_le measurable_const ((hx q.val.2.1).comp
        (measurable_id.prodMk (hr k).fst)))))

/-- The continuous native state is measurable at any measurable query time.
For an answer this query is the recorded native act time, not an external clock. -/
theorem activity_at_measurable_time (E : StateExperiment Ω N n T Λ J)
    (τ : Ω → ℝ) (hτ : Measurable τ) (i : Fin N) :
    Measurable (fun ω ↦ (E.supportHistory ω).x (τ ω) i) := by
  have hp := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.2.2.1
  have he : Measurable (fun ω ↦ (E.supportHistory ω).path ((τ ω).toNNReal)) :=
    continuous_eval.measurable.comp (hp.prodMk hτ.real_toNNReal)
  exact (measurable_pi_apply (.inr (.inl i))).comp (measurable_subtype_coe.comp he)

/-- RD1.1's response event can be read directly from the actual finite
native record and the activities at its marked time. Endpoint censoring
keeps an answer exactly at the deadline. -/
theorem answeredFrom_record_iff (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H : ℝ≥0) (ω : Ω) :
    ω ∈ answeredFrom E Q bar clearance τ H ↔ ∃ q ∈ Q, ∃ k : ℕ,
      (τ ω : ℝ) ≤ (E.supportRecord H false k ω).1 ∧
      (E.supportRecord H false k ω).2 = Sum.inl q.2.2 ∧
      bar + clearance ≤ (E.supportHistory ω).x (E.supportRecord H false k ω).1 q.1 ∧
      bar + clearance ≤ (E.supportHistory ω).x (E.supportRecord H false k ω).1 q.2.1 := by
  rw [answeredFrom_iff]
  constructor
  · rintro ⟨t,ho,ht,q,hq,hcue,himp,k,hact⟩
    rw [physicalGlobal_event_censor _ t H ht] at hact
    have hfixed := ((censorNativeEvent_some _ _ _).mp hact).1
    have hr := (slot_iff_event E H k ω t q.2.2).mpr hfixed
    exact ⟨q,hq,k,by simpa [hr] using ho,by rw [hr],
      by simpa [hr] using hcue,by simpa [hr] using himp⟩
  · rintro ⟨q,hq,k,ho,hlabel,hcue,himp⟩
    let s := (E.supportRecord H false k ω).1
    have hr : E.supportRecord H false k ω = (s, Sum.inl q.2.2) := Prod.ext rfl hlabel
    have hf := (slot_iff_event E H k ω s q.2.2).mp hr
    have hc := hf
    rw [physicalGlobal_event_eq] at hc
    obtain ⟨hg,hsH⟩ := (censorNativeEvent_some _ _ _).mp hc
    have hs0 := physicalGlobal_event_nonneg _ false k _ hg
    let t : ℝ≥0 := ⟨s,hs0⟩
    have htH : t ≤ H := hsH
    refine ⟨t,ho,htH,q,hq,hcue,himp,k,?_⟩
    rw [physicalGlobal_event_censor _ t H htH]
    exact (censorNativeEvent_some _ _ _).mpr ⟨hf,le_rfl⟩

/-- RD1.1: the original zero-onset record characterization. -/
theorem answered_record_iff (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) (ω : Ω) :
    ω ∈ answered E Q bar clearance H ↔ ∃ q ∈ Q, ∃ k : ℕ,
      (E.supportRecord H false k ω).2 = Sum.inl q.2.2 ∧
      bar + clearance ≤ (E.supportHistory ω).x (E.supportRecord H false k ω).1 q.1 ∧
      bar + clearance ≤ (E.supportHistory ω).x (E.supportRecord H false k ω).1 q.2.1 := by
  rw [answered,answeredFrom_record_iff E Q bar clearance (fun _ ↦ 0)]
  constructor
  · rintro ⟨q,hq,k,_,h⟩
    exact ⟨q,hq,k,h⟩
  · rintro ⟨q,hq,k,hl,hc,hi⟩
    have hr : E.supportRecord H false k ω = ((E.supportRecord H false k ω).1,Sum.inl q.2.2) :=
      Prod.ext rfl hl
    have he := (slot_iff_event E H k ω _ _).mp hr
    rw [physicalGlobal_event_eq] at he
    exact ⟨q,hq,k,physicalGlobal_event_nonneg _ _ _ _
      ((censorNativeEvent_some _ _ _).mp he).1,hl,hc,hi⟩

/-- The native slot's activity is known at the record deadline. The
query stays in [0,H], including the canonical absent slot at zero. -/
theorem activity_at_record_measurable (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (k : ℕ) (i : Fin N) :
    Measurable[E.ground.filtration H] (fun ω ↦
      (E.supportHistory ω).x (E.supportRecord H false k ω).1 i) := by
  have ht (ω : Ω) : (E.supportRecord H false k ω).1.toNNReal ≤ H :=
    Real.toNNReal_le_iff_le_coe.mpr (E.support_record_time_le H false k ω)
  have hr := (E.support_record_adapted H false k).fst.real_toNNReal
  have hp := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).2.2.1 H
  have hquery : Measurable[E.ground.filtration H] (fun ω ↦
      (⟨(E.supportRecord H false k ω).1.toNNReal,ht ω⟩ : Iic H)) := hr.subtype_mk
  let : MeasurableSpace Ω := E.ground.filtration H
  have hx := hp.comp (hquery.prodMk measurable_id)
  exact (measurable_pi_apply (.inr (.inl i))).comp (measurable_subtype_coe.comp hx)

/-- A stopping onset can be compared measurably with a deadline-known
native slot. Capping the onset at H retains precisely the needed information. -/
theorem onset_before_record_measurable (E : StateExperiment Ω N n T Λ J)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (H : ℝ≥0) (k : ℕ) :
    MeasurableSet[E.ground.filtration H]
      {ω | (τ ω : ℝ) ≤ (E.supportRecord H false k ω).1} := by
  have hcap : Measurable[E.ground.filtration H] (fun ω ↦ min (τ ω) H) := by
    have hm := ((hτ.min_const H).measurable_of_le (fun _ ↦ min_le_right _ _)).untopA
    have he : (fun ω ↦ (min (τ ω : WithTop ℝ≥0) (H : WithTop ℝ≥0)).untopA) =
        fun ω ↦ min (τ ω) H := by
      funext ω
      rw [← WithTop.coe_min]
      rfl
    rwa [he] at hm
  have hr := (E.support_record_adapted H false k).fst
  have he : {ω | (τ ω : ℝ) ≤ (E.supportRecord H false k ω).1} =
      {ω | (τ ω : WithTop ℝ≥0) ≤ H} ∩
        {ω | ((min (τ ω) H : ℝ≥0) : ℝ) ≤ (E.supportRecord H false k ω).1} := by
    ext ω
    simp only [mem_ofPred_eq,mem_inter_iff]
    constructor
    · intro h
      have ho : τ ω ≤ H := show (τ ω : ℝ) ≤ H from
        h.trans (E.support_record_time_le H false k ω)
      exact ⟨WithTop.coe_le_coe.mpr ho,by simpa only [min_eq_left ho] using h⟩
    · rintro ⟨ho,h⟩
      change ((min (τ ω) H : ℝ≥0) : ℝ) ≤ _ at h
      rw [min_eq_left (WithTop.coe_le_coe.mp ho)] at h
      exact h
  rw [he]
  have ho := hτ H
  let : MeasurableSpace Ω := E.ground.filtration H
  exact ho.inter (measurableSet_le hcap.coe_nnreal_real hr)

/-- RD6.1: answering after a stopping onset and by H is known at H. -/
theorem answeredFrom_adapted (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0) :
    MeasurableSet[E.ground.filtration H] (answeredFrom E Q bar clearance τ H) := by
  have he : answeredFrom E Q bar clearance τ H = ⋃ q : Q, ⋃ k : ℕ,
      {ω | (τ ω : ℝ) ≤ (E.supportRecord H false k ω).1 ∧
        (E.supportRecord H false k ω).2 = Sum.inl q.val.2.2 ∧
        bar + clearance ≤ (E.supportHistory ω).x (E.supportRecord H false k ω).1 q.val.1 ∧
        bar + clearance ≤ (E.supportHistory ω).x (E.supportRecord H false k ω).1 q.val.2.1} := by
    ext ω
    rw [answeredFrom_record_iff]
    simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists]
    constructor <;> rintro ⟨q,hq,k,h⟩ <;> exact ⟨q,hq,k,h⟩
  rw [he]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun k ↦ ?_
  have hr := E.support_record_adapted H false k
  have hx := activity_at_record_measurable E H k q.val.1
  have hy := activity_at_record_measurable E H k q.val.2.1
  have ho := onset_before_record_measurable E hτ H k
  let : MeasurableSpace Ω := E.ground.filtration H
  exact ho.inter ((measurableSet_eq_fun hr.snd measurable_const).inter
    ((measurableSet_le measurable_const hx).inter (measurableSet_le measurable_const hy)))

/-- RD1.1: answering by H is known at H on the own-noise run. -/
theorem answered_adapted (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) :
    MeasurableSet[E.ground.filtration H] (answered E Q bar clearance H) :=
  answeredFrom_adapted E Q bar clearance (isStoppingTime_const _ 0) H

/-- Timely answering is measurable on the actual own-noise continuation.
The stronger deadline-information statement is proved above. -/
theorem answered_measurable (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) : MeasurableSet (answered E Q bar clearance H) :=
  E.ground.filtration.le H _ (answered_adapted E Q bar clearance H)

/-- RD1.1: take the first native slot by whose time the common answer
read has passed; infinity when no slot has passed. Native ordering below
proves that this is precisely the first answering act, not a later slot. -/
def answerTimeFrom (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (ω : Ω) : WithTop ℝ≥0 := by
  classical
  exact if h : ∃ k, ∃ t : ℝ≥0, ∃ i, (E.supportHistory ω).event false k = some ((t : ℝ),i) ∧
      ω ∈ answeredFrom E Q bar clearance τ t then
    (E.supportHistory ω).hitTime false (Nat.find h) else ⊤

/-- RD1.1: first answer with onset zero. -/
def answerTime (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) : Ω → WithTop ℝ≥0 :=
  answerTimeFrom E Q bar clearance (fun _ ↦ 0)

/-- Ordered native slots have ordered times, derived on one finite
horizon containing both events. No event-spacing law is supplied. -/
private theorem event_time_mono (D : PhysicalGlobalData N n T Λ) (c : Bool)
    {k l : ℕ} (hkl : k ≤ l) {s t : ℝ≥0} {i j : Fin N}
    (hs : D.event c k = some ((s : ℝ), i)) (ht : D.event c l = some ((t : ℝ), j)) : s ≤ t := by
  rcases hkl.eq_or_lt with he | he
  · subst l
    have hp := Option.some.inj (hs.symm.trans ht)
    exact le_of_eq (NNReal.eq (congrArg Prod.fst hp))
  · let H := max s t
    have hs' : D.finiteEvent H c k = some ((s : ℝ),i) := by
      rw [physicalGlobal_event_eq]
      exact (censorNativeEvent_some _ _ _).mpr ⟨hs,le_max_left _ _⟩
    have ht' : D.finiteEvent H c l = some ((t : ℝ),j) := by
      rw [physicalGlobal_event_eq]
      exact (censorNativeEvent_some _ _ _).mpr ⟨ht,le_max_right _ _⟩
    have h := native_event_separated ((D.toFinite H).observe (D.toFinite H).coupledPath c)
      he hs' ht'
    change (s : ℝ) + D.pause c ≤ t at h
    exact show (s : ℝ) ≤ t by linarith [D.pause_pos c]

theorem answerFrom_time_le_iff (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H : ℝ≥0) (ω : Ω) :
    answerTimeFrom E Q bar clearance τ ω ≤ H ↔ ω ∈ answeredFrom E Q bar clearance τ H := by
  classical
  have witness (h : ω ∈ answeredFrom E Q bar clearance τ H) :
      ∃ k, ∃ t : ℝ≥0, ∃ i, (E.supportHistory ω).event false k = some ((t : ℝ),i) ∧
        ω ∈ answeredFrom E Q bar clearance τ t ∧ t ≤ H := by
    obtain ⟨t,ho,ht,q,hq,hc,hi,k,hk⟩ := (answeredFrom_iff E Q bar clearance τ H ω).mp h
    refine ⟨k,t,q.2.2,?_,(answeredFrom_iff E Q bar clearance τ t ω).mpr
      ⟨t,ho,le_rfl,q,hq,hc,hi,k,hk⟩,ht⟩
    rw [physicalGlobal_event_eq] at hk
    exact ((censorNativeEvent_some _ _ _).mp hk).1
  unfold answerTimeFrom
  split_ifs with hex
  · obtain ⟨s,i,hs,hsa⟩ := Nat.find_spec hex
    have he : (E.supportHistory ω).hitTime false (Nat.find hex) = s := by
      rw [PhysicalGlobalData.hitTime,hs]
      change (((s : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0) = s
      rw [Real.toNNReal_coe]
    rw [he,WithTop.coe_le_coe]
    constructor
    · intro h
      exact answerFrom_monotone E Q bar clearance τ h hsa
    · intro h
      obtain ⟨k,t,j,ht,hta,htH⟩ := witness h
      exact (event_time_mono (E.supportHistory ω) false
        (Nat.find_le ⟨t,j,ht,hta⟩) hs ht).trans htH
  · simp only [WithTop.not_top_le_coe,false_iff]
    intro h
    obtain ⟨k,t,i,hk,ha,_⟩ := witness h
    exact hex ⟨k,t,i,hk,ha⟩

/-- RD1.1: zero-onset event identity. -/
theorem answer_time_le_iff (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) (ω : Ω) :
    answerTime E Q bar clearance ω ≤ H ↔ ω ∈ answered E Q bar clearance H :=
  answerFrom_time_le_iff E Q bar clearance (fun _ ↦ 0) H ω

/-- RD6.1: the first post-onset native answer is a stopping time on
every admitted own-noise run, including a mark exactly at the onset. -/
theorem answerFrom_stopping_time_own_floor (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime E.ground.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    IsStoppingTime E.ground.filtration (answerTimeFrom E Q bar clearance τ) := by
  intro H
  have he : {ω | answerTimeFrom E Q bar clearance τ ω ≤ H} =
      answeredFrom E Q bar clearance τ H :=
    Set.ext (answerFrom_time_le_iff E Q bar clearance τ H)
  rw [he]
  exact answeredFrom_adapted E Q bar clearance hτ H

/-- RD1.1: the actual first answer is a stopping time on every admitted
mind's own noise, without right continuity of the filtration. -/
theorem answer_stopping_time_own_floor (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) :
    IsStoppingTime E.ground.filtration (answerTime E Q bar clearance) := by
  intro H
  have he : {ω | answerTime E Q bar clearance ω ≤ H} = answered E Q bar clearance H :=
    Set.ext (answer_time_le_iff E Q bar clearance H)
  rw [he]
  exact answered_adapted E Q bar clearance H

/-- RD1.1: every finite first-answer infimum is an actual answer mark,
with concurrent cue/implication at that exact time. -/
theorem answer_time_attained (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (ω : Ω) (t : ℝ≥0)
    (ht : answerTime E Q bar clearance ω = t) :
    ∃ q ∈ Q, bar+clearance ≤ (E.supportHistory ω).x t q.1 ∧
      bar+clearance ≤ (E.supportHistory ω).x t q.2.1 ∧
      ∃ k, (E.supportHistory ω).finiteEvent t false k = some ((t : ℝ),q.2.2) := by
  obtain ⟨s,hst,q,hq,hc,hi,k,hk⟩ := (answered_iff E Q bar clearance t ω).mp
    ((answer_time_le_iff E Q bar clearance t ω).mp ht.le)
  have hts : t ≤ s := WithTop.coe_le_coe.mp (ht ▸
    (answer_time_le_iff E Q bar clearance s ω).mpr
      ((answered_iff E Q bar clearance s ω).mpr ⟨s,le_rfl,q,hq,hc,hi,k,hk⟩))
  exact (le_antisymm hst hts) ▸ ⟨q,hq,hc,hi,k,hk⟩

/-- RD1.1: notice precedes understanding, which precedes answering,
with infinity allowed for any missing response. -/
theorem response_times_nested (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (ω : Ω) :
    noticeTime E Q bar clearance ω ≤ understandingTime E Q bar clearance ω ∧
      understandingTime E Q bar clearance ω ≤ answerTime E Q bar clearance ω := by
  constructor
  · induction hu : understandingTime E Q bar clearance ω using WithTop.recTopCoe with
    | top => exact le_top
    | coe H =>
      exact (notice_time_le_iff E Q bar clearance H ω).mpr
        ((response_nesting E Q bar clearance H).2
          ((understanding_time_le_iff E Q bar clearance H ω).mp hu.le))
  · induction ha : answerTime E Q bar clearance ω using WithTop.recTopCoe with
    | top => exact le_top
    | coe H =>
      exact (understanding_time_le_iff E Q bar clearance H ω).mpr
        ((response_nesting E Q bar clearance H).1
          ((answer_time_le_iff E Q bar clearance H ω).mp ha.le))

private theorem time_eq_inf_deadlines (t : WithTop ℝ≥0) (B : ℝ≥0 → Prop)
    (h : ∀ H : ℝ≥0, t ≤ H ↔ B H) : t = sInf ((fun H : ℝ≥0 ↦ (H : WithTop ℝ≥0)) '' {H | B H}) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨H,hH,rfl⟩
    exact (h H).mpr hH
  · induction t using WithTop.recTopCoe with
    | top => exact le_top
    | coe H => exact sInf_le ⟨H,(h H).mp le_rfl,rfl⟩

/-- RD1.1: all three response times are exactly the infima of successful
deadlines. The attainment theorems identify the actual reads at finite infima. -/
theorem response_times_infima (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (ω : Ω) :
    noticeTime E Q bar clearance ω = sInf ((fun H : ℝ≥0 ↦ (H : WithTop ℝ≥0)) ''
      {H | ω ∈ noticed E Q bar clearance H}) ∧
    understandingTime E Q bar clearance ω = sInf ((fun H : ℝ≥0 ↦ (H : WithTop ℝ≥0)) ''
      {H | ω ∈ understood E Q bar clearance H}) ∧
    answerTime E Q bar clearance ω = sInf ((fun H : ℝ≥0 ↦ (H : WithTop ℝ≥0)) ''
      {H | ω ∈ answered E Q bar clearance H}) :=
  ⟨time_eq_inf_deadlines _ _ (fun H ↦ notice_time_le_iff E Q bar clearance H ω),
    time_eq_inf_deadlines _ _ (fun H ↦ understanding_time_le_iff E Q bar clearance H ω),
    time_eq_inf_deadlines _ _ (fun H ↦ answer_time_le_iff E Q bar clearance H ω)⟩

end
end MindFormal.Readiness
