import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeRecallWindows
import MindFormal.Run.NativeRecordSpace
set_option linter.style.header false

namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set OwnNoiseToolkit MatchedSaving
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The same seven-category maps apply in every condition and session.
Question 1 is persuadability and is reverse-scored before averaging. -/
structure BeliefScale where
  raw : Fin 2 → ℝ → Fin 7

def BeliefScale.score (S : BeliefScale) (q : Fin 2) (lead : ℝ) : ℝ :=
  if q = 0 then (S.raw q lead).val + 1 else 7 - (S.raw q lead).val

theorem BeliefScale.score_range (S : BeliefScale) (q : Fin 2) (lead : ℝ) :
    S.score q lead ∈ Icc (1 : ℝ) 7 := by
  have h : (S.raw q lead).val ≤ 6 := Nat.le_of_lt_succ (S.raw q lead).isLt
  have hr : ((S.raw q lead).val : ℝ) ≤ 6 := by exact_mod_cast h
  have hz : (0 : ℝ) ≤ (S.raw q lead).val := Nat.cast_nonneg _
  unfold BeliefScale.score
  split_ifs <;> constructor <;> linarith

variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
  {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a}

/-- A finite native measurement protocol. The account and its nonempty
alternative set are distinct from the motor answer label. Output competence
is the brought fixed mapping, tested on arbitrary enclosed physical states;
IV/V implementation is separately proved by each native window.
`bins` tests the *computed* complete-pool/strongest-competitor interval,
never an actual high rating or an assumed event-activity advantage. -/
structure ConfidenceProtocol (C : RecallInputs L) (D : Type*) where
  scale : BeliefScale
  answer : Fin 2 → (Fin N ⊕ Unit) → ℝ
  answer_range : ∀ q label, answer q label ∈ Icc (1 : ℝ) 7
  plan : RecallPlan C (Bool × D)
  account : Bool × D → Fin N
  alternatives : Bool × D → Finset (Fin N)
  alternatives_nonempty : ∀ k, (alternatives k).Nonempty
  account_separate : ∀ k, account k ∉ alternatives k
  motor_separate : ∀ ω k q, account k ≠ plan.label ω k q
  measurement : ∀ ω (hω : ω ∈ B.stream) k q,
    ∀ t ∈ Icc (plan.window ω hω k q).lower (plan.window ω hω k q).upper,
    ∀ s : PhysicalState N n T Λ, C.Enclosed ω t s →
      answer q (Sum.inl (plan.label ω k q)) = scale.score q
        (accountLead (alternatives k) (alternatives_nonempty k) (mindActivity s.val) (account k))
  bins : ∀ ω (hω : ω ∈ B.stream) k q,
    ∀ t ∈ Icc (plan.window ω hω k q).lower (plan.window ω hω k q).upper,
    ∀ lead ∈ Icc
      (C.activityLo ω t (account k) -
        (alternatives k).sup' (alternatives_nonempty k) (C.activityHi ω t))
      (C.activityHi ω t (account k) -
        (alternatives k).sup' (alternatives_nonempty k) (C.activityLo ω t)),
      scale.score q lead = scale.score q
        (C.activityLo ω (plan.window ω hω k q).upper (account k) -
          (alternatives k).sup' (alternatives_nonempty k)
            (C.activityHi ω (plan.window ω hω k q).upper))

namespace ConfidenceProtocol
variable {C : RecallInputs L} {D : Type*} (P : ConfidenceProtocol C D)

def category (ω : Ω) (hω : ω ∈ B.stream) (k : Bool × D) (q : Fin 2) : ℝ :=
  P.scale.score q (C.activityLo ω (P.plan.window ω hω k q).upper (P.account k) -
    (P.alternatives k).sup' (P.alternatives_nonempty k)
      (C.activityHi ω (P.plan.window ω hω k q).upper))

def predicted (ω : Ω) (hω : ω ∈ B.stream) (k : Bool × D) : ℝ :=
  (P.category ω hω k 0 + P.category ω hω k 1) / 2

/-- This is the mean of the two *observed native answers*, including the
fixed coding of absent answers off the successful event. -/
def rating (k : Bool × D) (ω : Ω) : ℝ :=
  (P.answer 0 (P.plan.observed k ω 0) + P.answer 1 (P.plan.observed k ω 1)) / 2

theorem rating_range (k : Bool × D) (ω : Ω) : P.rating k ω ∈ Icc (1 : ℝ) 7 := by
  have h0 := P.answer_range 0 (P.plan.observed k ω 0)
  have h1 := P.answer_range 1 (P.plan.observed k ω 1)
  unfold rating
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]

theorem predicted_range (ω : Ω) (hω : ω ∈ B.stream) (k : Bool × D) :
    P.predicted ω hω k ∈ Icc (1 : ℝ) 7 := by
  have h0 : P.category ω hω k 0 ∈ Icc (1 : ℝ) 7 := P.scale.score_range 0 _
  have h1 : P.category ω hω k 1 ∈ Icc (1 : ℝ) 7 := P.scale.score_range 1 _
  unfold predicted
  constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]

theorem rating_integrable (k : Bool × D) : Integrable (P.rating k) E.ground.μ := by
  have := E.ground.probability
  have hm (q : Fin 2) : Measurable (fun ω ↦ P.answer q (P.plan.observed k ω q)) :=
    (measurable_of_finite (P.answer q)).comp
      (measurable_snd.comp (E.support_record_measurable H false (P.plan.slot k q)))
  have hmeas : Measurable (P.rating k) := (hm 0 |>.add (hm 1)).div_const 2
  apply Integrable.mono' (integrable_const (7 : ℝ)) hmeas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(P.rating_range k ω).1])]
    exact (P.rating_range k ω).2

/-- Computed value, full-input and strongest-competitor intervals determine
each fixed category on the very same native record. The actual answer time
may move anywhere in its certified window. -/
theorem rating_eq_predicted (hresponse : ∀ z, E.mind.response z = z) {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hω : ω ∈ B.stream)
    (hb : BoxPath B ω) (hn : NoisePath B ω) (k : Bool × D) :
    P.rating k ω = P.predicted ω hω k := by
  have one (q : Fin 2) : P.answer q (P.plan.observed k ω q) = P.category ω hω k q := by
    let W := P.plan.window ω hω k q
    obtain ⟨t,ht,he⟩ := W.realized hresponse hgood hω hb hn
    have hret : L.start ω ≤ t := (P.plan.after_retention ω hω k q).trans ht.1
    have htH : t ≤ H := ht.2.trans W.within
    have hact := C.activity_bounds hresponse hgood hω hb hn ⟨hret,htH⟩
    have hlead := accountLead_bounds (P.alternatives k) (P.alternatives_nonempty k)
      (C.activityLo ω t) (mindActivity ((E.supportHistory ω).state t))
      (C.activityHi ω t) hact (P.account k)
    have hm := P.measurement ω hω k q t ht _
      (C.enclosed hresponse hgood hω hb hn ⟨(L.start_nonneg ω).trans hret,htH⟩)
    have hc := P.bins ω hω k q t ht _ hlead
    have ho : P.plan.observed k ω q = Sum.inl (P.plan.label ω k q) := congrArg Prod.snd he
    rw [ho,hm]
    exact hc
  unfold rating predicted
  rw [one 0,one 1]

end ConfidenceProtocol
end
end MindFormal.ValueRetention
