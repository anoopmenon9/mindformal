import MindFormal.Chapters.Ch18.A641Awareness.NativeTransfer
import MindFormal.Tools.CompanionSharedEvidence.ReportMargins
import MindFormal.Tools.CompanionSharedEvidence.MovingMargin
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open Set MeasureTheory Transactions A641Awareness
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- A derived native execution certificate. Its primitive data pay the full
writer, original predictable innovation rows and causal stream, and its
windows certify release, qualification and every competing act. A measurable
record decoder alone is never taken as an execution witness. -/
theorem native_decoder_execution (D : NativeComparisonData E H)
    (W : NativeComparisonWindows D) :
    ∃ S, NativeComparisonCertificate D W S ∧
      ∀ (L : Type) [MeasurableSpace L] [MeasurableSingletonClass L]
        (decode : (Fin (W.K+1) → Fin N ⊕ Unit) → L), Measurable decode →
        Measurable (fun ω ↦ decode (fun k ↦ Sum.inl (W.winner ω k))) →
        ∀ label : L,
        (E.ground.μ.map (fun ω ↦ decode (fun k ↦ (E.supportRecord H W.c k ω).2))).real
          {r | r ≠ label} ≤
        (E.ground.μ.map (fun ω ↦ decode (fun k ↦ Sum.inl (W.winner ω k)))).real
          {r | r ≠ label}+D.price := by
  let := E.ground.probability
  obtain ⟨S,cert⟩ := native_comparison_certificate D W
  refine ⟨S,cert,?_⟩
  intro L _ _ decode hd hr label
  have tv := cert.2.2.2.2.2.2.2.1 L _ decode hd hr
  have bound := tv_event_error _ _ tv {r | r ≠ label} (measurableSet_singleton label).compl
  linarith [(abs_le.mp bound).2]

/-- MC2's finite decoder execution statement on every specified conditional
type/continuation experiment. Conditional stream error is part of the
reference error or of D's complete failure bill. The actual error is bounded
by reference error plus that bill; tolerance needs strict slack. It provides
no upgrade to exact decodability or common knowledge.
Supplied proof steps: none. -/
@[clause "21.12" 4]
theorem result_21_12_4 (D : NativeComparisonData E H) (W : NativeComparisonWindows D) :
    ∃ S, NativeComparisonCertificate D W S ∧
      ∀ (L : Type) [MeasurableSpace L] [MeasurableSingletonClass L]
        (decode : (Fin (W.K+1) → Fin N ⊕ Unit) → L), Measurable decode →
        Measurable (fun ω ↦ decode (fun k ↦ Sum.inl (W.winner ω k))) →
        ∀ label : L,
        (E.ground.μ.map (fun ω ↦ decode (fun k ↦ (E.supportRecord H W.c k ω).2))).real
          {r | r ≠ label} ≤
        (E.ground.μ.map (fun ω ↦ decode (fun k ↦ Sum.inl (W.winner ω k)))).real
          {r | r ≠ label}+D.price :=
  native_decoder_execution D W

end
end MindFormal.CompanionSharedEvidence
