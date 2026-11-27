import MindFormal.Chapters.Ch20.PreparationOnset
import MindFormal.Chapters.Ch20.CaptureBounds

set_option linter.style.header false

namespace MindFormal.Readiness
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- CA14 on RD1.2's actual changed/control experiments, indexed by any
probe set and every deadline. Mutual comparison means precisely equal
response and false-response profiles; owners need not be identical. -/
theorem native_profile_preorder {X D : Type*}
    (E control : X → D → StateExperiment Ω N n T Λ J)
    (Q : D → Instrument N) (bar clearance : ℝ) :
    let r := fun x (q : D × ℝ≥0) ↦ responseProfile (E x) Q bar clearance q.1 q.2
    let f := fun x (q : D × ℝ≥0) ↦ falseProfile (control x) Q bar clearance q.1 q.2
    let rel := fun x y ↦ ∀ q, r x q ≤ r y q ∧ f y q ≤ f x q
    (∀ x, rel x x) ∧ (∀ x y z, rel x y → rel y z → rel x z) ∧
      ∀ x y, (rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y) :=
  selective_profile_preorder _ _

/-- CA14 on RD6.1's complete preparation experiments, including their
failures. Each owner may have its own onset; comparison uses their full
unconditional profiles. The same scalar obstruction applies via
no_real_selective_representation to these two functions. -/
theorem after_profile_preorder {X D : Type*}
    (E control : X → D → StateExperiment Ω N n T Λ J)
    (Q : D → Instrument N) (bar clearance : ℝ) (τ : X → Ω → ℝ≥0) :
    let r := fun x (q : D × ℝ≥0) ↦ responseAfterProfile (E x) Q bar clearance (τ x) q.1 q.2
    let f := fun x (q : D × ℝ≥0) ↦ falseAfterProfile (control x) Q bar clearance (τ x) q.1 q.2
    let rel := fun x y ↦ ∀ q, r x q ≤ r y q ∧ f y q ≤ f x q
    (∀ x, rel x x) ∧ (∀ x y z, rel x y → rel y z → rel x z) ∧
      ∀ x y, (rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y) :=
  selective_profile_preorder _ _

/-- The capture corollary's pathwise step is derived from CA5's sharp
envelope, on every implication carrier in the fixed instrument. Its
premises bound the moving target, the own noise and the numerical
envelope, not the activity that is to be excluded. Any inclusive onset
and deadline within the certified horizon use the same Readiness read. -/
theorem capture_events_subset (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) (L : ℝ≥0)
    (τ deadline : Ω → ℝ≥0) (hdeadline : ∀ ω, deadline ω ≤ L)
    (bad : Set Ω) (upper b : Fin N → ℝ)
    (hb : ∀ q ∈ Q, 0 ≤ b q.2.1)
    (hT : ∀ ω ∉ bad, ∀ q ∈ Q, ∀ s ∈ Icc (0 : ℝ) L,
      (E.supportHistory ω).target q.2.1 s ≤ upper q.2.1)
    (hN : ∀ ω ∉ bad, ∀ q ∈ Q, ∀ s : ℝ≥0, s ≤ L →
      |(E.supportHistory ω).driver s (.inr (.inl q.2.1))| ≤ b q.2.1)
    (hclear : ∀ ω ∉ bad, ∀ q ∈ Q, ∀ t ∈ Icc (0 : ℝ) L,
      upper q.2.1 + ((E.supportHistory ω).x 0 q.2.1 - upper q.2.1) *
        Real.exp (-E.mind.activity.ν*t) + 2*b q.2.1 < bar + clearance) :
    {ω | ω ∈ answeredFrom E Q bar clearance τ (deadline ω)} ⊆ bad ∧
      {ω | ω ∈ understoodFrom E Q bar clearance τ (deadline ω)} ⊆ bad := by
  have hquiet : ∀ ω ∉ bad, ∀ q ∈ Q, ∀ t ∈ Icc (0 : ℝ) L,
      (E.supportHistory ω).x t q.2.1 < bar + clearance := by
    intro ω hω q hq t ht
    exact ((Capture.activity_envelope_own E ω L q.2.1 (hb q hq)
      (fun s hs ↦ ⟨le_max_right _ _,hT ω hω q hq s hs⟩)
      (hN ω hω q hq) t ht).2).trans_lt (hclear ω hω q hq t ht)
  have hu : {ω | ω ∈ understoodFrom E Q bar clearance τ (deadline ω)} ⊆ bad := by
    rintro ω ⟨t,ht,q,hq,_,hi⟩
    by_contra hω
    exact (not_le_of_gt (hquiet ω hω q hq t
      ⟨(τ ω).coe_nonneg.trans ht.1,ht.2.trans (hdeadline ω)⟩)) hi
  refine ⟨?_,hu⟩
  rintro ω ⟨t,ht,q,hq,hc,hi,_⟩
  exact hu ⟨t,ht,q,hq,hc,hi⟩

/-- Capture on RD1.2: CA5 exclusion outside chance q bounds both the
answer chance and the interpretation chance by q. Apply this theorem to
the changed arm and the control arm for their respective coordinates. -/
theorem capture_chances (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) (H : ℝ≥0)
    (bad : Set Ω) (q : ℝ) (hbad : E.ground.μ.real bad ≤ q)
    (upper b : Fin N → ℝ)
    (hb : ∀ c ∈ Q, 0 ≤ b c.2.1)
    (hT : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ∈ Icc (0 : ℝ) H,
      (E.supportHistory ω).target c.2.1 s ≤ upper c.2.1)
    (hN : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s : ℝ≥0, s ≤ H →
      |(E.supportHistory ω).driver s (.inr (.inl c.2.1))| ≤ b c.2.1)
    (hclear : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ t ∈ Icc (0 : ℝ) H,
      upper c.2.1 + ((E.supportHistory ω).x 0 c.2.1 - upper c.2.1) *
        Real.exp (-E.mind.activity.ν*t) + 2*b c.2.1 < bar + clearance) :
    E.ground.μ.real (answered E Q bar clearance H) ≤ q ∧
      E.ground.μ.real (understood E Q bar clearance H) ≤ q := by
  have := E.ground.probability
  obtain ⟨ha,hu⟩ := capture_events_subset E Q bar clearance H (fun _ ↦ 0)
    (fun _ ↦ H) (fun _ ↦ le_rfl) bad upper b hb hT hN hclear
  exact ⟨(measureReal_mono ha).trans hbad,(measureReal_mono hu).trans hbad⟩

/-- The same CA5 certificate also bounds RD6.1's complete post-onset
response chances. A finite common horizon covers the bounded onset plus
the available response time; no successful-preparation conditioning occurs. -/
theorem capture_after_chances (E : StateExperiment Ω N n T Λ J)
    (Q : Instrument N) (bar clearance : ℝ) (τ : Ω → ℝ≥0) (H L : ℝ≥0)
    (hdeadline : ∀ ω, τ ω + H ≤ L)
    (bad : Set Ω) (q : ℝ) (hbad : E.ground.μ.real bad ≤ q)
    (upper b : Fin N → ℝ)
    (hb : ∀ c ∈ Q, 0 ≤ b c.2.1)
    (hT : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ∈ Icc (0 : ℝ) L,
      (E.supportHistory ω).target c.2.1 s ≤ upper c.2.1)
    (hN : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s : ℝ≥0, s ≤ L →
      |(E.supportHistory ω).driver s (.inr (.inl c.2.1))| ≤ b c.2.1)
    (hclear : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ t ∈ Icc (0 : ℝ) L,
      upper c.2.1 + ((E.supportHistory ω).x 0 c.2.1 - upper c.2.1) *
        Real.exp (-E.mind.activity.ν*t) + 2*b c.2.1 < bar + clearance) :
    E.ground.μ.real {ω | answerTimeFrom E Q bar clearance τ ω ≤
      ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)} ≤ q ∧
    E.ground.μ.real {ω | understandingTimeFrom E Q bar clearance τ ω ≤
      ((τ ω+H : ℝ≥0) : WithTop ℝ≥0)} ≤ q := by
  have := E.ground.probability
  obtain ⟨ha,hu⟩ := capture_events_subset E Q bar clearance L τ
    (fun ω ↦ τ ω+H) hdeadline bad upper b hb hT hN hclear
  constructor
  · apply (measureReal_mono (show _ ⊆ bad from fun ω hω ↦
      ha ((after_event_reads E Q bar clearance τ H ω).1.mp hω))).trans hbad
  · apply (measureReal_mono (show _ ⊆ bad from fun ω hω ↦
      hu ((after_event_reads E Q bar clearance τ H ω).2.mp hω))).trans hbad

end
end MindFormal.Readiness
