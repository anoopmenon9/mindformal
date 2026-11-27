import MindFormal.Run.A769RestartConsumers.Cut
import MindFormal.Run.ReadinessAnswer
import MindFormal.Run.GivenHistoryRecords.Awareness
import MindFormal.Run.A699Shared.CutNativeClocks

set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! Reads of the complete continuation record after a cut.

The record keeps every member's whole path and both clock records at every
integer horizon. From it are read: the arrival in mind of any content at any
level (`recordArrival`); RD1.1's concurrent cue/implication read
(`interpretationSet`); and RD1.1's answer read, the same concurrent read at a
native V mark with the calibrated output label (`answerSet`), both endpoints of
the window counted. Each read is measurable, and on any continuation it is the
continuation's own read (`*_record`). On the continuation after an onset `σ`
the answer read is exactly the original run's read over `[σ, σ + H]` on its
original V record, a mark exactly at onset counted as a response
(`answered_cut_iff`). -/

namespace MindFormal.A769RestartConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
open scoped NNReal ENNReal

variable {A : Type*} {N n : A → ℕ} {V Λ : A → Type*}

/-- The activity of content `i` of member `a` at elapsed time `t`, read from
the record's path. -/
def recordActivity (ρ : ContRecord A N n V Λ) (a : A) (t : ℝ) (i : Fin (N a)) : ℝ :=
  mindActivity (ρ.1.2.1 a t.toNNReal) i

/-- Member `a`'s action (V) record through the integer horizon `⌈H⌉₊`, read
from the record. -/
def recordActs (ρ : ContRecord A N n V Λ) (a : A) (H : ℝ≥0) (k : ℕ) :
    ActionSlot (Fin (N a)) :=
  ρ.2.2.1 ⌈H⌉₊ a false k

/-- RD1.1's answer read on the record, window `[0, H]`. -/
def answerSet (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    Set (ContRecord A N n V Λ) :=
  {ρ | Readiness.answerRead (recordActivity ρ a) (recordActs ρ a H) Q bar clearance 0 H}

/-- RD1.1's concurrent interpretation read on the record, window `[0, H]`. -/
def interpretationSet (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    Set (ContRecord A N n V Λ) :=
  {ρ | Readiness.understandingRead (recordActivity ρ a) Q bar clearance 0 H}

/-- The first time content `i` of member `a` reaches level `α`, read from the
record's path; infinity if it never does. -/
def recordArrival (a : A) (i : Fin (N a)) (α : ℝ) (ρ : ContRecord A N n V Λ) : ℝ≥0∞ :=
  levelHit (fun t ρ ↦ mindActivity ((ρ : ContRecord A N n V Λ).1.2.1 a t) i) α ρ

/-- Every arrival time, read from the complete continuation record. -/
def recordArrivals (ρ : ContRecord A N n V Λ) : (Σ a : A, Fin (N a)) × ℝ → ℝ≥0∞ :=
  fun q ↦ recordArrival q.1.1 q.1.2 q.2 ρ

theorem recordActs_measurable (a : A) (H : ℝ≥0) (k : ℕ) :
    Measurable fun ρ : ContRecord A N n V Λ ↦ recordActs ρ a H k := by
  have h1 : Measurable fun ρ : ContRecord A N n V Λ ↦ ρ.2.2.1 := measurable_snd.snd.fst
  have h2 : Measurable fun w : NativeWindowCode A N ↦ w ⌈H⌉₊ a false k :=
    (measurable_pi_apply k).comp ((measurable_pi_apply false).comp ((measurable_pi_apply a).comp
      (measurable_pi_apply ⌈H⌉₊)))
  exact h2.comp h1

section Measurable
variable [∀ a, Finite (V a)] [∀ a, Finite (Λ a)]

/-- The record's path of member `a`, evaluated at a time, is measurable
jointly in the record and the time. -/
theorem recordPath_eval (a : A) :
    Measurable fun p : ContRecord A N n V Λ × ℝ≥0 ↦ p.1.1.2.1 a p.2 := by
  have : ∀ a, Fintype (V a) := fun a ↦ Fintype.ofFinite (V a)
  have : ∀ a, Fintype (Λ a) := fun a ↦ Fintype.ofFinite (Λ a)
  have he : Measurable fun p : ContRecord A N n V Λ × ℝ≥0 ↦ (p.2, p.1.1.2.1 a) :=
    measurable_snd.prodMk ((measurable_pi_apply a).comp measurable_fst.fst.snd.fst)
  exact (measurable_path_eval (E := MindState (Fin (N a)) (n a) (V a) (Λ a))).comp he

theorem recordActivity_joint (a : A) (i : Fin (N a)) :
    Measurable fun p : ContRecord A N n V Λ × ℝ ↦ recordActivity p.1 a p.2 i := by
  have h := (recordPath_eval (N := N) (n := n) (V := V) (Λ := Λ) a).comp (measurable_fst.prodMk
    (measurable_real_toNNReal.comp measurable_snd))
  change Measurable fun p : ContRecord A N n V Λ × ℝ ↦
    (p.1.1.2.1 a p.2.toNNReal) (.inr (.inl i))
  exact (measurable_pi_apply _).comp h

theorem answerSet_measurable (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (H : ℝ≥0) : MeasurableSet (answerSet (n := n) (V := V) (Λ := Λ) a Q bar clearance H) :=
  Readiness.answerRead_measurable (fun ρ ↦ recordActivity ρ a) (fun ρ ↦ recordActs ρ a H) Q
    bar clearance (fun _ ↦ 0) (fun _ ↦ H)
    (recordActivity_joint (N := N) (n := n) (V := V) (Λ := Λ) a)
    (recordActs_measurable a H)
    measurable_const measurable_const

theorem interpretationSet_measurable (a : A) (Q : Readiness.Instrument (N a))
    (bar clearance : ℝ) (H : ℝ≥0) :
    MeasurableSet (interpretationSet (n := n) (V := V) (Λ := Λ) a Q bar clearance H) := by
  refine Readiness.understandingRead_measurable (fun ρ ↦ recordActivity ρ a) Q bar clearance
    0 H (fun t i ↦ ?_) (fun ρ i ↦ ?_)
  · exact (recordActivity_joint a i).comp (measurable_id.prodMk measurable_const)
  · change Continuous fun t : ℝ≥0 ↦ (ρ.1.2.1 a (t : ℝ).toNNReal) (.inr (.inl i))
    simp only [Real.toNNReal_coe]
    exact (continuous_apply _).comp (ρ.1.2.1 a).continuous

theorem recordArrival_measurable (a : A) (i : Fin (N a)) (α : ℝ) :
    Measurable (recordArrival (n := n) (V := V) (Λ := Λ) a i α) := by
  have hX : StronglyAdapted (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (ContRecord A N n V Λ)))
      (fun t (ρ : ContRecord A N n V Λ) ↦ mindActivity (ρ.1.2.1 a t) i) :=
    fun t ↦ ((measurable_pi_apply (Sum.inr (Sum.inl i))).comp ((recordPath_eval a).comp
      (measurable_id.prodMk measurable_const))).stronglyMeasurable
  exact (isStoppingTime_levelHit hX (fun ρ ↦ (continuous_apply _).comp (ρ.1.2.1 a).continuous)
    α).measurable'

theorem recordArrivals_measurable :
    Measurable (recordArrivals (A := A) (N := N) (n := n) (V := V) (Λ := Λ)) :=
  measurable_pi_iff.mpr fun _ ↦ recordArrival_measurable _ _ _

end Measurable

section Continuation
variable [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] {Ω J : Type*}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (X : ObservedContinuation μ ℱ A N n V Λ J)

/-- RD1.1's answer read on a continuation, window `[0, H]`, on its own V
record through `H`. -/
def answered (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    Set Ω :=
  {ω | Readiness.answerRead (fun t i ↦ mindActivity (X.path a t.toNNReal ω) i)
    (fun k ↦ (X.records H ω a false).val.val k) Q bar clearance 0 H}

/-- RD1.1's concurrent interpretation read on a continuation, window `[0, H]`. -/
def interpreted (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) :
    Set Ω :=
  {ω | Readiness.understandingRead (fun t i ↦ mindActivity (X.path a t.toNNReal ω) i) Q
    bar clearance 0 H}

theorem recordActivity_record (ω : Ω) (a : A) (t : ℝ) (i : Fin (N a)) :
    recordActivity (contRecord X ω) a t i = mindActivity (X.path a t.toNNReal ω) i := by
  simp [recordActivity, contRecord, ObservedContinuation.offerRecord, offerPath, offerTime,
    ObservedContinuation.pathCode, GroupsWorld.pathCode]

/-- A full slot of the encounter window with entry zero and no exit is the
slot itself. -/
theorem encounterSlot_full_iff {C : Type*} (s : ActionSlot C) {t : ℝ} (ht : 0 ≤ t) (i : C) :
    encounterSlot 0 ⊤ true true s = (t, Sum.inl i) ↔ s = (t, Sum.inl i) := by
  simp only [encounterSlot, NNReal.coe_zero, sub_zero, true_and, le_top, ite_true, and_true]
  constructor
  · intro h
    by_cases hc : (0 : ℝ) < s.1 ∨ 0 = s.1
    · simp only [hc, ite_true] at h
      exact h
    · simp only [hc, ite_false] at h
      simp [emptyActionSlot] at h
  · rintro rfl
    simp only [ht.lt_or_eq, ite_true]

theorem recordActs_slot (ω : Ω) (a : A) (H : ℝ≥0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H)
    (i : Fin (N a)) :
    (∃ k, recordActs (contRecord X ω) a H k = (t, Sum.inl i)) ↔
      ∃ k, (X.records H ω a false).val.val k = (t, Sum.inl i) := by
  have hpre := X.records_prefix (show H ≤ (⌈H⌉₊ : ℝ≥0) from Nat.le_ceil H) ω a
  have hc : ∀ k, (X.records H ω a false).val.val k =
      if slotTime ((X.records ⌈H⌉₊ ω a false).val.val k) ≤ (H : WithTop ℝ≥0) then
        (X.records ⌈H⌉₊ ω a false).val.val k else emptyActionSlot _ := by
    intro k
    rw [hpre]
    exact censorHistory_val _ _ k
  have hr : ∀ k, recordActs (contRecord X ω) a H k =
      encounterSlot 0 ⊤ true true ((X.records ⌈H⌉₊ ω a false).val.val k) := by
    intro k
    simp [recordActs, contRecord, ObservedContinuation.offerRecord, offerTime]
  have htH : slotTime ((t, Sum.inl i) : ActionSlot (Fin (N a))) ≤ (H : WithTop ℝ≥0) := by
    unfold slotTime
    exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr ht.2)
  refine exists_congr fun k ↦ ?_
  rw [hr, encounterSlot_full_iff _ ht.1, hc]
  constructor
  · intro h
    rw [h]
    simp only [htH, ite_true]
  · intro h
    split_ifs at h with hs
    · exact h
    · simp [emptyActionSlot] at h

/-- On any continuation the record's answer read is its own answer read. -/
theorem answered_record (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (H : ℝ≥0) :
    contRecord X ⁻¹' answerSet a Q bar clearance H = answered X a Q bar clearance H := by
  ext ω
  simp only [mem_preimage, answerSet, answered, mem_ofPred_eq, Readiness.answerRead,
    recordActivity_record]
  constructor
  · rintro ⟨t, ht, q, hq, hc, hi, hk⟩
    exact ⟨t, ht, q, hq, hc, hi, (recordActs_slot X ω a H ht q.2.2).mp hk⟩
  · rintro ⟨t, ht, q, hq, hc, hi, hk⟩
    exact ⟨t, ht, q, hq, hc, hi, (recordActs_slot X ω a H ht q.2.2).mpr hk⟩

/-- On any continuation the record's interpretation read is its own. -/
theorem interpreted_record (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ)
    (H : ℝ≥0) :
    contRecord X ⁻¹' interpretationSet a Q bar clearance H =
      interpreted X a Q bar clearance H := by
  ext ω
  have h : recordActivity (contRecord X ω) a =
      fun t i ↦ mindActivity (X.path a t.toNNReal ω) i :=
    funext fun t ↦ funext fun i ↦ recordActivity_record X ω a t i
  simp only [mem_preimage, interpretationSet, interpreted, mem_ofPred_eq, h]

/-- On any continuation the record's arrival is the continuation's own arrival. -/
theorem arrival_record (a : A) (i : Fin (N a)) (α : ℝ) (ω : Ω) :
    recordArrival a i α (contRecord X ω) = GivenHistoryRecords.arrival X a i α ω := by
  have hp : (fun t (_ : Unit) ↦ mindActivity ((contRecord X ω).1.2.1 a t) i) =
      fun t _ ↦ GivenCompleteHistory.activity X a t ω i := funext fun t ↦ funext fun _ ↦ by
    simp [contRecord, ObservedContinuation.offerRecord, offerPath, offerTime,
      ObservedContinuation.pathCode, GroupsWorld.pathCode, GivenCompleteHistory.activity]
  change levelHit (fun t (_ : Unit) ↦ mindActivity ((contRecord X ω).1.2.1 a t) i) α () =
    levelHit (fun t (_ : Unit) ↦ GivenCompleteHistory.activity X a t ω i) α ()
  rw [hp]

end Continuation

section Onset
variable [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] {Ω J : Type*}
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

/-- A post-onset mark of the cut record is an original mark at onset plus its
elapsed time, and conversely, including a mark exactly at onset. -/
theorem onset_slot_iff (c : ℝ≥0) (H : ℝ≥0) (ω : Ω) (a : A) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin (N a)) :
    (∃ k, (onsetHistory c (r.records (c + H) ω a false).val).val k = (t, Sum.inl i)) ↔
      ∃ k, (r.records (c + H) ω a false).val.val k = (c + t, Sum.inl i) := by
  set h := (r.records (c + H) ω a false).val
  constructor
  · rintro ⟨k, hk⟩
    have hl : ((onsetHistory c h).val k).2 = .inl i := by rw [hk]
    have htime := onsetHistory_time c h hl
    refine ⟨RetainedClock.nextIndex (actionPast c h) + k,
      Prod.ext ?_ ((onsetHistory_slot c h k i).mp hl)⟩
    rw [hk] at htime
    simp only at htime ⊢
    linarith
  · rintro ⟨m, hm⟩
    have hge : RetainedClock.nextIndex (actionPast c h) ≤ m := by
      by_contra hlt
      have hfull := RetainedClock.nextIndex_minimal (actionPast c h) (not_le.mp hlt)
      have hpast : (h.val m).1 < c := by
        by_contra hnot
        apply hfull
        simp only [actionPast, hnot, ite_false]
        rfl
      rw [hm] at hpast
      simp only at hpast
      linarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    refine ⟨k, ?_⟩
    have hl : ((onsetHistory c h).val k).2 = .inl i := (onsetHistory_slot c h k i).mpr (by rw [hm])
    have htime := onsetHistory_time c h hl
    rw [hm] at htime
    refine Prod.ext ?_ ?_
    · rw [htime]; simp only; ring
    · rw [hl]

/-- The continuation after a finite stopping onset `σ` answers by `H` exactly
when the original run passes RD1.1's answer read over `[σ, σ + H]` on its
original V record: a mark exactly at onset counts as a response. -/
theorem answered_cut_iff {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) (ω : Ω) :
    ω ∈ answered (cutObserved r hσ) a Q bar clearance H ↔
      Readiness.answerRead (fun t i ↦ mindActivity (r.path a t.toNNReal ω) i)
        (fun k ↦ (r.records (σ ω + H) ω a false).val.val k) Q bar clearance (σ ω)
        (σ ω + H) := by
  have h := Readiness.answerRead_shift (fun t i ↦ mindActivity
      ((cutObserved r hσ).path a t.toNNReal ω) i)
    (fun t i ↦ mindActivity (r.path a t.toNNReal ω) i)
    (fun k ↦ ((cutObserved r hσ).records H ω a false).val.val k)
    (fun k ↦ (r.records (σ ω + H) ω a false).val.val k) Q bar clearance (σ ω) H
    (fun t ht ↦ by
      funext i
      change mindActivity (r.path a (σ ω + t.toNNReal) ω) i =
        mindActivity (r.path a ((σ ω : ℝ) + t).toNNReal ω) i
      rw [Real.toNNReal_add (σ ω).coe_nonneg ht.1, Real.toNNReal_coe])
    (fun t ht i ↦ by
      simp only [cut_native_records]
      exact onset_slot_iff r (σ ω) H ω a ht.1 i)
  simp only [answered, mem_ofPred_eq]
  rw [h]

/-- The continuation after a finite stopping onset `σ` interprets by `H`
exactly when the original run passes RD1.1's concurrent read over
`[σ, σ + H]`. -/
theorem interpreted_cut_iff {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)))
    (a : A) (Q : Readiness.Instrument (N a)) (bar clearance : ℝ) (H : ℝ≥0) (ω : Ω) :
    ω ∈ interpreted (cutObserved r hσ) a Q bar clearance H ↔
      Readiness.understandingRead (fun t i ↦ mindActivity (r.path a t.toNNReal ω) i) Q
        bar clearance (σ ω) (σ ω + H) := by
  have h := Readiness.understandingRead_shift (fun t i ↦ mindActivity
      ((cutObserved r hσ).path a t.toNNReal ω) i)
    (fun t i ↦ mindActivity (r.path a t.toNNReal ω) i) Q bar clearance (σ ω) H
    (fun t ht ↦ by
      funext i
      change mindActivity (r.path a (σ ω + t.toNNReal) ω) i =
        mindActivity (r.path a ((σ ω : ℝ) + t).toNNReal ω) i
      rw [Real.toNNReal_add (σ ω).coe_nonneg ht.1, Real.toNNReal_coe])
  simp only [interpreted, mem_ofPred_eq]
  rw [h]

end Onset
end
end MindFormal.A769RestartConsumers
