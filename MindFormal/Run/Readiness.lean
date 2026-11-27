import MindFormal.Run.SupportRecords
set_option linter.style.header false

namespace MindFormal.Readiness
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A fixed calibrated carrier list: cue, implication, native output. -/
abbrev Instrument (N : ℕ) := Finset (Fin N × Fin N × Fin N)

/-- RD1.1: the cue read of an activity path, between the inclusive onset
and deadline. The carrier list, bar and clearance are the instrument data. -/
def noticeRead (x : ℝ → Fin N → ℝ) (Q : Instrument N)
    (bar clearance onset deadline : ℝ) : Prop :=
  ∃ t ∈ Icc onset deadline, ∃ q ∈ Q, bar + clearance ≤ x t q.1

/-- RD1.1: the same path read requires concurrent cue and implication.
Neither an earlier cue nor an earlier implication passes this test. -/
def understandingRead (x : ℝ → Fin N → ℝ) (Q : Instrument N)
    (bar clearance onset deadline : ℝ) : Prop :=
  ∃ t ∈ Icc onset deadline, ∃ q ∈ Q,
    bar + clearance ≤ x t q.1 ∧ bar + clearance ≤ x t q.2.1

/-- RD1.1: the same concurrent read at a recorded native answer. Both
window endpoints count. The record supplies times and labels, not a policy. -/
def answerRead (x : ℝ → Fin N → ℝ) (record : ℕ → ActionSlot (Fin N))
    (Q : Instrument N) (bar clearance onset deadline : ℝ) : Prop :=
  ∃ t ∈ Icc onset deadline, ∃ q ∈ Q,
    bar + clearance ≤ x t q.1 ∧ bar + clearance ≤ x t q.2.1 ∧
      ∃ k, record k = (t, Sum.inl q.2.2)

/-- Changing only the time origin preserves the concurrent path read. -/
theorem understandingRead_shift (x y : ℝ → Fin N → ℝ) (Q : Instrument N)
    (bar clearance onset H : ℝ)
    (hx : ∀ t ∈ Icc 0 H, x t = y (onset + t)) :
    understandingRead x Q bar clearance 0 H ↔
      understandingRead y Q bar clearance onset (onset+H) := by
  constructor
  · rintro ⟨t,ht,q,hq,hc,hi⟩
    rw [hx t ht] at hc hi
    exact ⟨onset + t,⟨by linarith [ht.1],by linarith [ht.2]⟩,q,hq,hc,hi⟩
  · rintro ⟨t,ht,q,hq,hc,hi⟩
    have hs : t-onset ∈ Icc 0 H := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he := hx (t-onset) hs
    rw [add_sub_cancel] at he
    exact ⟨t-onset,hs,q,hq,by rwa [he],by rwa [he]⟩

/-- Changing the time origin in the common answer read preserves every
mark, including one at the inclusive onset. -/
theorem answerRead_shift (x y : ℝ → Fin N → ℝ)
    (r s : ℕ → ActionSlot (Fin N)) (Q : Instrument N) (bar clearance onset H : ℝ)
    (hx : ∀ t ∈ Icc 0 H, x t = y (onset + t))
    (hr : ∀ t ∈ Icc 0 H, ∀ i, (∃ k, r k = (t, Sum.inl i)) ↔
      ∃ k, s k = (onset + t, Sum.inl i)) :
    answerRead x r Q bar clearance 0 H ↔
      answerRead y s Q bar clearance onset (onset+H) := by
  constructor
  · rintro ⟨t,ht,q,hq,hc,hi,hk⟩
    rw [hx t ht] at hc hi
    exact ⟨onset + t,⟨by linarith [ht.1],by linarith [ht.2]⟩,q,hq,hc,hi,
      (hr t ht _).mp hk⟩
  · rintro ⟨t,ht,q,hq,hc,hi,hk⟩
    have hs : t-onset ∈ Icc 0 H := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he := hx (t-onset) hs
    have hm := hr (t-onset) hs q.2.2
    rw [add_sub_cancel] at he hm
    exact ⟨t-onset,hs,q,hq,by rwa [he],by rwa [he],hm.mpr hk⟩

def noticed (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) : Set Ω :=
  {ω | noticeRead (E.supportHistory ω).x Q bar clearance 0 H}

/-- RD6.1: the common interpretation read after the declared onset. -/
def understoodFrom (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H : ℝ≥0) : Set Ω :=
  {ω | understandingRead (E.supportHistory ω).x Q bar clearance (τ ω) H}

def understood (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) : Set Ω :=
  understoodFrom E Q bar clearance (fun _ ↦ 0) H

/-- RD6.1: the common answer read on the original native record after
onset. The inclusive onset counts as a response, not a preparatory act. -/
def answeredFrom (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H : ℝ≥0) : Set Ω :=
  {ω | answerRead (E.supportHistory ω).x
    (fun k ↦ E.supportRecord H false k ω) Q bar clearance (τ ω) H}

/-- The shared read uses the actual native record retained through H.
Horizon compatibility retains an action exactly at either endpoint. -/
def answered (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) : Set Ω :=
  answeredFrom E Q bar clearance (fun _ ↦ 0) H

theorem slot_iff_event (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (k : ℕ) (ω : Ω) (t : ℝ) (i : Fin N) :
    E.supportRecord H false k ω = (t, Sum.inl i) ↔
      (E.supportHistory ω).finiteEvent H false k = some (t,i) := by
  rw [E.support_record_eq, physicalGlobal_native_event]
  cases he : (E.supportHistory ω).finiteEvent H false k with
  | none => simp [emptyActionSlot]
  | some p => simp [Prod.ext_iff]

/-- The in-place path read agrees exactly with the original native
endpoint test, including actions at zero and at the deadline. -/
theorem answeredFrom_iff (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H : ℝ≥0) (ω : Ω) :
    ω ∈ answeredFrom E Q bar clearance τ H ↔ ∃ t : ℝ≥0, τ ω ≤ t ∧ t ≤ H ∧ ∃ q ∈ Q,
    bar + clearance ≤ (E.supportHistory ω).x t q.1 ∧
    bar + clearance ≤ (E.supportHistory ω).x t q.2.1 ∧
    ∃ k, (E.supportHistory ω).finiteEvent t false k = some ((t : ℝ),q.2.2) := by
  constructor
  · rintro ⟨t,ht,q,hq,hc,hi,k,hk⟩
    refine ⟨⟨t,(τ ω).coe_nonneg.trans ht.1⟩,ht.1,ht.2,q,hq,hc,hi,k,?_⟩
    rw [physicalGlobal_event_censor _ ⟨t,(τ ω).coe_nonneg.trans ht.1⟩ H ht.2]
    exact (censorNativeEvent_some _ _ _).mpr ⟨(slot_iff_event E H k ω t _).mp hk,le_rfl⟩
  · rintro ⟨t,ho,ht,q,hq,hc,hi,k,hk⟩
    refine ⟨t,⟨ho,ht⟩,q,hq,hc,hi,k,?_⟩
    apply (slot_iff_event E H k ω t _).mpr
    rw [physicalGlobal_event_censor _ t H ht] at hk
    exact ((censorNativeEvent_some _ _ _).mp hk).1

/-- RD1.1's zero-onset specialization keeps its original statement. -/
theorem answered_iff (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) (ω : Ω) :
    ω ∈ answered E Q bar clearance H ↔ ∃ t : ℝ≥0, t ≤ H ∧ ∃ q ∈ Q,
    bar + clearance ≤ (E.supportHistory ω).x t q.1 ∧
    bar + clearance ≤ (E.supportHistory ω).x t q.2.1 ∧
    ∃ k, (E.supportHistory ω).finiteEvent t false k = some ((t : ℝ),q.2.2) := by
  simpa only [answered,zero_le,true_and] using
    answeredFrom_iff E Q bar clearance (fun _ ↦ 0) H ω

/-- RD1.1-2: answer entails simultaneous calibrated access, which entails
notice. Two unrelated earlier visits to awareness cannot pass this read. -/
theorem response_nesting (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (H : ℝ≥0) :
    answered E Q bar clearance H ⊆ understood E Q bar clearance H ∧
    understood E Q bar clearance H ⊆ noticed E Q bar clearance H := by
  constructor
  · rintro ω ⟨t,ht,q,hq,hcue,himp,_⟩
    exact ⟨t,ht,q,hq,hcue,himp⟩
  · rintro ω ⟨t,ht,q,hq,hcue,_⟩
    exact ⟨t,ht,q,hq,hcue⟩

/-- Longer deadlines enlarge the same post-onset answer read. -/
theorem answerFrom_monotone (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) (τ : Ω → ℝ≥0) : Monotone (answeredFrom E Q bar clearance τ) := by
  intro H H' hHH' ω hω
  rw [answeredFrom_iff] at hω ⊢
  obtain ⟨t,ho,ht,hrest⟩ := hω
  exact ⟨t,ho,ht.trans hHH',hrest⟩

/-- Longer deadlines enlarge answer events on the same continuation. -/
theorem answer_monotone (E : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (bar clearance : ℝ) : Monotone (answered E Q bar clearance) :=
  answerFrom_monotone E Q bar clearance (fun _ ↦ 0)

/-- RD1.2: larger horizons enlarge both continuous carrier reads. -/
theorem continuous_reads_monotone (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) :
    Monotone (noticed E Q bar clearance) ∧ Monotone (understood E Q bar clearance) := by
  constructor <;> intro H K h ω hω
  · obtain ⟨t,ht,q,hq,hc⟩ := hω
    exact ⟨t,⟨ht.1,ht.2.trans h⟩,q,hq,hc⟩
  · obtain ⟨t,ht,q,hq,hc,hi⟩ := hω
    exact ⟨t,⟨ht.1,ht.2.trans h⟩,q,hq,hc,hi⟩

/-- Empty carriers cannot produce an answer by any finite deadline. -/
theorem no_carriers (E : StateExperiment Ω N n T Λ J) (bar clearance : ℝ) (H : ℝ≥0) :
    answered E ∅ bar clearance H = ∅ := by
  ext ω
  simp [answered, answeredFrom, answerRead]

/-- Required incoming reserve for a matched activity comparison. `c` is
the complete activity amplification, e.g. Lψ F_L(H)/σ; `other` is the
entire rival/input discrepancy bill, not just the useful cue. -/
def reserveNeeded (clearance c Z other : ℝ) : ℝ := (2 * clearance / c - other) / Z

/-- Algebraic reserve necessity, with all divisors and the full comparison
bill explicit. This does not postulate an activity gap as the conclusion. -/
theorem reserve_necessary {clearance c Z other K gap : ℝ}
    (hc : 0 < c) (hZ : 0 < Z) (hlower : 2 * clearance ≤ gap)
    (hupper : gap ≤ c * (Z * K + other)) : reserveNeeded clearance c Z other ≤ K := by
  unfold reserveNeeded
  rw [div_le_iff₀ hZ, sub_le_iff_le_add, div_le_iff₀ hc]
  nlinarith

/-- RD3.6-8's single-interval budget corner with ordinary activity floors,
conditional on the named projected-reserve comparison throughout that same
interval. For separate repair/read intervals use the chapter's two-stage
theorem. Below the repair deadline, native answer
probability is bounded by control failure plus the complete comparison
failure. The missing native projection/feedback estimate is exactly
`projectedReserveComparison`; no independence or supplied winner is used. -/
theorem preparation_deadline_own_floor_corner
    (E control : StateExperiment Ω N n T Λ J) (Q : Instrument N)
    (H : ℝ≥0) (bar clearance c Z other entry repair noise : ℝ)
    (hc : 0 < c) (hZ : 0 < Z) (hrepair : 0 < repair)
    (badControl badComparison : Set Ω) (εControl εComparison : ℝ)
    (hbadControl : E.ground.μ.real badControl ≤ εControl)
    (hbadComparison : E.ground.μ.real badComparison ≤ εComparison)
    (controlQuiet : ∀ ω, ω ∉ badControl → ∀ t : ℝ≥0, t ≤ H → ∀ q ∈ Q,
      (control.supportHistory ω).x t q.2.1 ≤ bar - clearance)
    (projectedReserveComparison : ∀ ω, ω ∉ badComparison →
      ∀ t : ℝ≥0, t ≤ H → ∀ q ∈ Q,
      (E.supportHistory ω).x t q.2.1 - (control.supportHistory ω).x t q.2.1 ≤
        c * (Z * (entry + repair * H + 2 * noise) + other))
    (hdeadline : (H : ℝ) <
      max 0 ((reserveNeeded clearance c Z other - entry - 2 * noise) / repair)) :
    E.ground.μ.real (answered E Q bar clearance H) ≤ εControl + εComparison := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hshort : entry + repair * H + 2 * noise < reserveNeeded clearance c Z other := by
    have h := (lt_max_iff.mp hdeadline).resolve_left (not_lt_of_ge H.property)
    rw [lt_div_iff₀ hrepair] at h
    nlinarith
  apply (measureReal_mono (μ := E.ground.μ) (s₂ := badControl ∪ badComparison) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add hbadControl hbadComparison))
  intro ω hω
  obtain ⟨t,ht,q,hq,_,himp,_⟩ := (answered_iff E Q bar clearance H ω).mp hω
  by_contra hn
  have hc' : ω ∉ badControl := fun h ↦ hn (Or.inl h)
  have he' : ω ∉ badComparison := fun h ↦ hn (Or.inr h)
  have hquiet := controlQuiet ω hc' t ht q hq
  have hcomp := projectedReserveComparison ω he' t ht q hq
  have hk := reserve_necessary hc hZ (by linarith : 2 * clearance ≤
    (E.supportHistory ω).x t q.2.1 - (control.supportHistory ω).x t q.2.1) hcomp
  exact (not_le_of_gt hshort) hk

end
end MindFormal.Readiness
