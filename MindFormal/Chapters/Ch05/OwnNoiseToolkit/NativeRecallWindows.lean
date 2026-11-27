import MindFormal.Chapters.Ch05.OwnNoiseToolkit.NativeRecallInputs
import MindFormal.Run.SupportRecords
set_option linter.style.header false

namespace MindFormal.ValueRetention
noncomputable section
open MeasureTheory Set OwnNoiseToolkit MatchedSaving
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : IntegratedBox E H}
  {i : Fin N} {m : Fin n} {a : T} {L : LearnedHistory B i m a}

/-- Primitive IV/V tests on the computed enclosure. `clock = true`
includes both awareness and attention qualification; `false` uses the
output mask and action threshold. Every eligible rival participates in
strict score dominance. Clocks are the actual distinct refractory clocks.
No winner, focus pulse or event time is supplied as a field. -/
structure RecallWindow (C : RecallInputs L) (ω : Ω) (clock : Bool)
    (slot : ℕ) (label : Fin N) where
  phase : ℝ
  lower : ℝ
  upper : ℝ
  phase_nonneg : 0 ≤ phase
  phase_lower : phase ≤ lower
  ordered : lower ≤ upper
  within : upper ≤ H
  release : phase ≤ ((E.supportHistory ω).native H clock).release slot ∧
    ((E.supportHistory ω).native H clock).release slot ≤ upper
  before : ∀ t ∈ Ico phase lower, ∀ s : PhysicalState N n T Λ,
    C.Enclosed ω t s → ∀ j, E.mind.reads.guards clock s j < 0
  qualification : ∀ s : PhysicalState N n T Λ, C.Enclosed ω upper s →
    0 ≤ E.mind.reads.guards clock s label
  dominance : ∀ t ∈ Icc lower upper, ∀ s : PhysicalState N n T Λ,
    C.Enclosed ω t s → ∀ j, j ≠ label → 0 ≤ E.mind.reads.guards clock s j →
      0 ≤ E.mind.reads.guards clock s label ∧
        E.mind.reads.scores clock s j < E.mind.reads.scores clock s label

namespace RecallWindow
variable {C : RecallInputs L} {ω : Ω} {clock : Bool} {slot : ℕ} {label : Fin N}
  (W : RecallWindow C ω clock slot label)

/-- Original first native crossing, including releases inside the bracket.
Strict score tests exclude an uncertified tangency or tie. The actual input
and pulse errors have already been paid for in every mode of the enclosure. -/
theorem realized (hresponse : ∀ z, E.mind.response z = z)
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hω : ω ∈ B.stream)
    (hb : BoxPath B ω) (hn : NoisePath B ω) :
    ∃ t ∈ Icc W.lower W.upper, E.supportRecord H clock slot ω = (t, Sum.inl label) := by
  have enc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :=
    C.enclosed hresponse hgood hω hb hn ht
  obtain ⟨t,ht,he⟩ := native_first_certificate
    (((E.supportHistory ω).native H clock).search slot) label W.release.2 W.within
    (fun t hrt htl j ↦ W.before t
      ⟨W.release.1.trans hrt,htl⟩ _
      (enc t ⟨W.phase_nonneg.trans (W.release.1.trans hrt),
        htl.le.trans (W.ordered.trans W.within)⟩) j)
    (W.qualification _ (enc W.upper
      ⟨W.phase_nonneg.trans (W.phase_lower.trans W.ordered),W.within⟩))
    (fun t ht j hj hq ↦ W.dominance t ht _
      (enc t ⟨W.phase_nonneg.trans (W.phase_lower.trans ht.1),ht.2.trans W.within⟩) j hj hq)
  exact ⟨t,ht,(E.support_record_event_iff H clock slot ω t label).mpr he⟩

end RecallWindow

/-- Two native answers for each condition and each assigned session.
An arbitrary finite delay index keeps the scale fixed across sessions. -/
structure RecallPlan (C : RecallInputs L) (D : Type*) where
  slot : D → Fin 2 → ℕ
  label : Ω → D → Fin 2 → Fin N
  window : ∀ ω ∈ B.stream, ∀ d q, RecallWindow C ω false (slot d q) (label ω d q)
  after_retention : ∀ ω (hω : ω ∈ B.stream) d q, L.start ω ≤ (window ω hω d q).lower

namespace RecallPlan
variable {C : RecallInputs L} {D : Type*} (P : RecallPlan C D)

def observed (d : D) (ω : Ω) (q : Fin 2) : Fin N ⊕ Unit :=
  (E.supportRecord H false (P.slot d q) ω).2

theorem records (hresponse : ∀ z, E.mind.response z = z) {ω : Ω}
    (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hω : ω ∈ B.stream)
    (hb : BoxPath B ω) (hn : NoisePath B ω) (d : D) :
    P.observed d ω = fun q ↦ Sum.inl (P.label ω d q) := by
  funext q
  obtain ⟨t,_,he⟩ := (P.window ω hω d q).realized hresponse hgood hω hb hn
  exact congrArg Prod.snd he

end RecallPlan
end
end MindFormal.ValueRetention
