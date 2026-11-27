import MindFormal.Run.A674GeneralNoise.Contract
import MindFormal.Run.ReadinessAnswer
import MindFormal.Tools.SequentialEvents

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A678NativeRoles.GroupResponse
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def activity (a : A) (ω : Ω) (t : ℝ) (i : Fin (N a)) : ℝ :=
  mindActivity (E.observed.path a t.toNNReal ω) i

def record (a : A) (H : ℝ≥0) (ω : Ω) : ℕ → ActionSlot (Fin (N a)) :=
  (E.observed.records H ω a false).val.val

theorem activity_joint (a : A) (i : Fin (N a)) :
    Measurable (fun p : Ω × ℝ ↦ activity E a p.1 p.2 i) := by
  have hp : Measurable (fun p : Ω × ℝ ↦ (E.observed.pathCode p.1) a) :=
    ((measurable_pi_apply a).comp E.observed.measurable_pathCode).comp measurable_fst
  exact (measurable_pi_apply (.inr (.inl i))).comp
    (continuous_eval.measurable.comp (hp.prodMk measurable_snd.real_toNNReal))

theorem record_measurable (a : A) (H : ℝ≥0) (k : ℕ) :
    Measurable (fun ω ↦ record E a H ω k) :=
  (measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
      ((measurable_pi_apply a).comp
        ((E.observed.measurable_records H).mono (ℱ.le H) le_rfl)))))

theorem record_act_prefix (a : A) {H K : ℝ≥0} (hHK : H ≤ K) (ω : Ω)
    (k : ℕ) (t : ℝ) (out : Fin (N a)) (h : record E a H ω k = (t, Sum.inl out)) :
    record E a K ω k = (t, Sum.inl out) := by
  have hs := congrArg (fun h : ClockHistories (N a) ↦ (h false).val.val k)
    (E.observed.records_prefix hHK ω a)
  change record E a H ω k = (censorHistory H (E.observed.records K ω a false).val).val k at hs
  rw [censorHistory_val] at hs
  split_ifs at hs with ht
  · exact hs.symm.trans h
  · have he := congrArg Prod.snd (hs.symm.trans h)
    cases he

variable (Q : (a : A) → Readiness.Instrument (N a)) (clearance : ℝ) (onset : ℝ≥0)

/-- An actual V mark, with its own cue and implication jointly above its
own bar plus clearance at the marked time. No partner's state is pooled. -/
def memberAnswer (a : A) (H : ℝ≥0) : Set Ω :=
  {ω | Readiness.answerRead (activity E a ω) (record E a H ω) (Q a)
    (E.observed.member a).reads.awarenessBar clearance onset H}

/-- The control read deliberately needs no answering act: unwarranted
concurrent interpretation itself is a false alarm in RD1.2. -/
def memberUnderstanding (a : A) (H : ℝ≥0) : Set Ω :=
  {ω | Readiness.understandingRead (activity E a ω) (Q a)
    (E.observed.member a).reads.awarenessBar clearance onset H}

theorem memberAnswer_measurable (a : A) (H : ℝ≥0) :
    MeasurableSet (memberAnswer E Q clearance onset a H) :=
  Readiness.answerRead_measurable (activity E a) (fun ω ↦ record E a H ω) (Q a)
    _ clearance (fun _ ↦ (onset : ℝ)) (fun _ ↦ (H : ℝ))
    (activity_joint E a) (record_measurable E a H) measurable_const measurable_const

theorem memberUnderstanding_measurable (a : A) (H : ℝ≥0) :
    MeasurableSet (memberUnderstanding E Q clearance onset a H) := by
  apply Readiness.understandingRead_measurable _ (Q a) _ clearance onset H
  · intro t i
    exact (activity_joint E a i).comp (measurable_id.prodMk measurable_const)
  · intro ω i
    simpa only [activity, Real.toNNReal_coe, GivenCompleteHistory.activity] using
      GivenCompleteHistory.activity_continuous E.observed a ω i

theorem answer_implies_understanding (a : A) (H : ℝ≥0) :
    memberAnswer E Q clearance onset a H ⊆ memberUnderstanding E Q clearance onset a H := by
  rintro ω ⟨t, ht, q, hq, hc, hi, _⟩
  exact ⟨t, ht, q, hq, hc, hi⟩

theorem member_monotone (a : A) :
    Monotone (memberAnswer E Q clearance onset a) ∧
      Monotone (memberUnderstanding E Q clearance onset a) := by
  constructor
  · intro H K hHK ω hω
    obtain ⟨t, ht, q, hq, hc, hi, k, hk⟩ := hω
    exact ⟨t, ⟨ht.1, ht.2.trans (by exact_mod_cast hHK)⟩, q, hq, hc, hi, k,
      record_act_prefix E a hHK ω k t q.2.2 hk⟩
  · intro H K hHK ω hω
    obtain ⟨t, ht, q, hq, hc, hi⟩ := hω
    exact ⟨t, ⟨ht.1, ht.2.trans (by exact_mod_cast hHK)⟩, q, hq, hc, hi⟩

variable (eligible : Finset A)

def answer (H : ℝ≥0) : Set Ω := ⋃ a : eligible, memberAnswer E Q clearance onset a.val H
def interpretation (H : ℝ≥0) : Set Ω :=
  ⋃ a : eligible, memberUnderstanding E Q clearance onset a.val H

theorem events_measurable (H : ℝ≥0) :
    MeasurableSet (answer E Q clearance onset eligible H) ∧
      MeasurableSet (interpretation E Q clearance onset eligible H) :=
  ⟨MeasurableSet.iUnion (fun a ↦ memberAnswer_measurable E Q clearance onset a.val H),
    MeasurableSet.iUnion (fun a ↦ memberUnderstanding_measurable E Q clearance onset a.val H)⟩

/-- Both coordinates are marks of the actual joint native paths. Keeping
them in the encounter record makes its conditional reads cover the response
and interpretation events, including interpretation without a native answer. -/
def outcomeMarks (H : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  ((answer E Q clearance onset eligible H).indicator (fun _ ↦ 1) ω,
    (interpretation E Q clearance onset eligible H).indicator (fun _ ↦ 1) ω)

theorem outcomeMarks_measurable (H : ℝ≥0) :
    Measurable (outcomeMarks E Q clearance onset eligible H) :=
  (measurable_const.indicator (events_measurable E Q clearance onset eligible H).1).prodMk
    (measurable_const.indicator (events_measurable E Q clearance onset eligible H).2)

theorem group_nesting (H : ℝ≥0) :
    answer E Q clearance onset eligible H ⊆ interpretation E Q clearance onset eligible H := by
  rintro ω hω
  obtain ⟨a, ha⟩ := mem_iUnion.mp hω
  exact mem_iUnion.mpr ⟨a, answer_implies_understanding E Q clearance onset a.val H ha⟩

theorem events_monotone :
    Monotone (answer E Q clearance onset eligible) ∧
      Monotone (interpretation E Q clearance onset eligible) := by
  constructor
  · intro H K h ω hω
    obtain ⟨a, ha⟩ := mem_iUnion.mp hω
    exact mem_iUnion.mpr ⟨a, (member_monotone E Q clearance onset a.val).1 h ha⟩
  · intro H K h ω hω
    obtain ⟨a, ha⟩ := mem_iUnion.mp hω
    exact mem_iUnion.mpr ⟨a, (member_monotone E Q clearance onset a.val).2 h ha⟩

/-- A group's answer is an actual qualifying native mark in an eligible
member. The record time is tested against both inclusive window endpoints. -/
theorem answer_iff_slots (H : ℝ≥0) (ω : Ω) :
    ω ∈ answer E Q clearance onset eligible H ↔ ∃ a : eligible, ∃ q ∈ Q a.val, ∃ k : ℕ,
      (record E a.val H ω k).2 = Sum.inl q.2.2 ∧
      (record E a.val H ω k).1 ∈ Icc (onset : ℝ) (H : ℝ) ∧
      (E.observed.member a.val).reads.awarenessBar + clearance ≤
        activity E a.val ω (record E a.val H ω k).1 q.1 ∧
      (E.observed.member a.val).reads.awarenessBar + clearance ≤
        activity E a.val ω (record E a.val H ω k).1 q.2.1 := by
  simp only [answer, mem_iUnion, memberAnswer, mem_ofPred_eq,
    Readiness.answerRead_iff_slots]

/-- RD4.1 on one native joint law. Arbitrarily correlated member events
obey these bounds; marginal frequencies never supply a product law. -/
theorem union_bounds (H : ℝ≥0) :
    ((∀ a : eligible, μ.real (memberAnswer E Q clearance onset a.val H) ≤
        μ.real (answer E Q clearance onset eligible H)) ∧
      μ.real (answer E Q clearance onset eligible H) ≤
        min 1 (∑ a : eligible, μ.real (memberAnswer E Q clearance onset a.val H))) ∧
    ((∀ a : eligible, μ.real (memberUnderstanding E Q clearance onset a.val H) ≤
        μ.real (interpretation E Q clearance onset eligible H)) ∧
      μ.real (interpretation E Q clearance onset eligible H) ≤
        min 1 (∑ a : eligible, μ.real (memberUnderstanding E Q clearance onset a.val H))) := by
  have hb (F : eligible → Set Ω) :
      (∀ a, μ.real (F a) ≤ μ.real (⋃ a, F a)) ∧
        μ.real (⋃ a, F a) ≤ min 1 (∑ a, μ.real (F a)) :=
    ⟨fun a ↦ measureReal_mono (subset_iUnion F a),
      le_min measureReal_le_one (measureReal_iUnion_fintype_le _)⟩
  exact ⟨hb (fun a ↦ memberAnswer E Q clearance onset a.val H),
    hb (fun a ↦ memberUnderstanding E Q clearance onset a.val H)⟩

theorem empty_instrument (empty : ∀ a ∈ eligible, Q a = ∅) (H : ℝ≥0) :
    answer E Q clearance onset eligible H = ∅ ∧
      interpretation E Q clearance onset eligible H = ∅ := by
  constructor <;> ext ω <;>
    simp only [answer, interpretation, mem_iUnion, memberAnswer, memberUnderstanding,
      mem_ofPred_eq, mem_empty_iff_false, iff_false] <;>
    rintro ⟨a, t, ht, q, hq, _⟩ <;>
    simp only [empty a.val a.property, Finset.notMem_empty] at hq

/-- The response and false-alarm coordinates of one calibrated group
probe. Each is evaluated on its own complete native changed/control run.
Different probes need no probability distribution on the probe domain. -/
structure JointInstrumentLaw
    (control : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) : Prop where
  measured : ∀ H, MeasurableSet (answer E Q clearance onset eligible H) ∧
    MeasurableSet (interpretation control Q clearance onset eligible H)
  actual_answer : ∀ H ω,
    ω ∈ answer E Q clearance onset eligible H ↔ ∃ a : eligible, ∃ q ∈ Q a.val, ∃ k : ℕ,
      (record E a.val H ω k).2 = Sum.inl q.2.2 ∧
      (record E a.val H ω k).1 ∈ Icc (onset : ℝ) (H : ℝ) ∧
      (E.observed.member a.val).reads.awarenessBar + clearance ≤
        activity E a.val ω (record E a.val H ω k).1 q.1 ∧
      (E.observed.member a.val).reads.awarenessBar + clearance ≤
        activity E a.val ω (record E a.val H ω k).1 q.2.1
  actual_false_interpretation : ∀ H ω,
    ω ∈ interpretation control Q clearance onset eligible H ↔
      ∃ a : eligible, ∃ t ∈ Icc (onset : ℝ) (H : ℝ), ∃ q ∈ Q a.val,
        (control.observed.member a.val).reads.awarenessBar + clearance ≤
          activity control a.val ω t q.1 ∧
        (control.observed.member a.val).reads.awarenessBar + clearance ≤
          activity control a.val ω t q.2.1
  nesting : ∀ H, answer E Q clearance onset eligible H ⊆
    interpretation E Q clearance onset eligible H
  response_bounds : ∀ H,
    (∀ a : eligible, μ.real (memberAnswer E Q clearance onset a.val H) ≤
      μ.real (answer E Q clearance onset eligible H)) ∧
    μ.real (answer E Q clearance onset eligible H) ≤
      min 1 (∑ a : eligible, μ.real (memberAnswer E Q clearance onset a.val H))
  false_bounds : ∀ H,
    (∀ a : eligible, μ.real (memberUnderstanding control Q clearance onset a.val H) ≤
      μ.real (interpretation control Q clearance onset eligible H)) ∧
    μ.real (interpretation control Q clearance onset eligible H) ≤
      min 1 (∑ a : eligible, μ.real (memberUnderstanding control Q clearance onset a.val H))
  monotone : Monotone (fun H ↦ μ.real (answer E Q clearance onset eligible H)) ∧
    Monotone (fun H ↦ μ.real (interpretation control Q clearance onset eligible H))
  range : ∀ H, μ.real (answer E Q clearance onset eligible H) ∈ Icc 0 1 ∧
    μ.real (interpretation control Q clearance onset eligible H) ∈ Icc 0 1
  empty : (∀ a ∈ eligible, Q a = ∅) → ∀ H,
    answer E Q clearance onset eligible H = ∅ ∧
      interpretation control Q clearance onset eligible H = ∅

theorem joint_instrument_law
    (control : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    JointInstrumentLaw E Q clearance onset eligible control := by
  refine ⟨fun H ↦ ⟨(events_measurable E Q clearance onset eligible H).1,
      (events_measurable control Q clearance onset eligible H).2⟩,
    answer_iff_slots E Q clearance onset eligible, ?_,
    group_nesting E Q clearance onset eligible,
    fun H ↦ (union_bounds E Q clearance onset eligible H).1,
    fun H ↦ (union_bounds control Q clearance onset eligible H).2,
    ⟨fun _ _ h ↦ measureReal_mono ((events_monotone E Q clearance onset eligible).1 h),
      fun _ _ h ↦ measureReal_mono ((events_monotone control Q clearance onset eligible).2 h)⟩,
    fun _ ↦ ⟨⟨measureReal_nonneg, measureReal_le_one⟩,
      ⟨measureReal_nonneg, measureReal_le_one⟩⟩,
    fun he H ↦ ⟨(empty_instrument E Q clearance onset eligible he H).1,
      (empty_instrument control Q clearance onset eligible he H).2⟩⟩
  intro H ω
  simp only [interpretation, mem_iUnion, memberUnderstanding, mem_ofPred_eq,
    Readiness.understandingRead]

end
end MindFormal.A678NativeRoles.GroupResponse
