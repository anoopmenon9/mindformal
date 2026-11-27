import MindFormal.Tools.A891RecordCoexistence.ConnectedSupport
import MindFormal.Tools.CompanionSharedEvidence.ReportMargins

set_option linter.style.header false

namespace MindFormal.A891RecordCoexistence
noncomputable section
open Set MeasureTheory CompanionSocial CompanionSharedEvidence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exact joint-law identification, as opposed to small TV, checks native
support including the null missing-report symbols. No actual conditional
independence premise is introduced. -/
theorem report_law_connected (μ : Measure Ω) (read : Ω → ReportWorld)
    (hm : Measurable read) (C : BinaryReception)
    (law : μ.map read = C.reportLaw) (hd : 0 < C.disagreement) :
    ConnectedSupport μ (fun ω ↦ (read ω).2.1) (fun ω ↦ (read ω).2.2) := by
  have event (S : Set ReportWorld) : μ (read ⁻¹' S) = C.law (completeReport ⁻¹' S) := by
    have h := congrArg (fun ν : Measure ReportWorld ↦ ν S) law
    rw [Measure.map_apply hm (Set.to_countable S).measurableSet,
      BinaryReception.reportLaw, Measure.map_apply (measurable_of_countable completeReport)
        (Set.to_countable S).measurableSet] at h
    exact h
  have nl : μ {ω | (read ω).2.1 = none} = 0 := by
    have h := event {x | x.2.1 = none}
    simpa [completeReport] using h
  have nr : μ {ω | (read ω).2.2 = none} = 0 := by
    have h := event {x | x.2.2 = none}
    simpa [completeReport] using h
  have pair (a b : Bool) : supportPair μ (fun ω ↦ (read ω).2.1)
      (fun ω ↦ (read ω).2.2) (some a) (some b) := by
    have h := event {x | x.2.1 = some a ∧ x.2.2 = some b}
    have hp := C.positive_report_pairs hd a b
    unfold supportPair at hp ⊢
    change μ (read ⁻¹' {x | x.2.1 = some a ∧ x.2.2 = some b}) ≠ 0
    rw [h]
    simpa only [preimage_ofPred_eq, completeReport, Option.some.injEq] using hp
  have lr (a b : Bool) : SupportComponent μ (fun ω ↦ (read ω).2.1)
      (fun ω ↦ (read ω).2.2) (.inl (some a)) (.inr (some b)) :=
    Relation.ReflTransGen.single (pair a b)
  have rl (a b : Bool) : SupportComponent μ (fun ω ↦ (read ω).2.1)
      (fun ω ↦ (read ω).2.2) (.inr (some b)) (.inl (some a)) :=
    Relation.ReflTransGen.single (pair a b)
  intro u hu v hv
  cases u with
  | inl a =>
    cases a with
    | none => exact (hu nl).elim
    | some a =>
      cases v with
      | inl b =>
        cases b with
        | none => exact (hv nl).elim
        | some b =>
          exact (lr a false).trans (rl b false)
      | inr b =>
        cases b with
        | none => exact (hv nr).elim
        | some b => exact lr a b
  | inr a =>
    cases a with
    | none => exact (hu nr).elim
    | some a =>
      cases v with
      | inl b =>
        cases b with
        | none => exact (hv nl).elim
        | some b => exact rl b a
      | inr b =>
        cases b with
        | none => exact (hv nr).elim
        | some b =>
          exact (rl false a).trans (lr false b)

end
end MindFormal.A891RecordCoexistence
