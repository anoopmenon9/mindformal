import MindFormal.Tools.A891RecordCoexistence.ConnectedSupport
import MindFormal.Tools.CompanionSharedEvidence.ReportMargins

set_option linter.style.header false

namespace MindFormal.A891RecordCoexistence
noncomputable section
open Set MeasureTheory CompanionSharedEvidence

/-- Constancy only on positive record cells, and AE for the actual variable. -/
def CommonConstants {Ω R S : Type*} [MeasurableSpace Ω] (K : Type*)
    (μ : Measure Ω) (X : Ω → R) (Y : Ω → S) : Prop :=
  ∀ (f : R → K) (g : S → K) (U : Ω → K),
    (fun ω ↦ f (X ω)) =ᵐ[μ] U → (fun ω ↦ g (Y ω)) =ᵐ[μ] U →
    ∃ v, (∀ r, μ {ω | X ω = r} ≠ 0 → f r = v) ∧
      (∀ s, μ {ω | Y ω = s} ≠ 0 → g s = v) ∧ U =ᵐ[μ] fun _ ↦ v

/-- Full source/report event margins, with missing reports retained in
the joint law; the last implication states the strict nonvacuity condition. -/
def ReportConclusion {Ω : Type*} [MeasurableSpace Ω] (K : Type*)
    (μ : Measure Ω) (read : Ω → ReportWorld) (C : BinaryReception) (ε : ℝ) : Prop :=
  (|(μ.map read).real reportsAgree - (1 - C.disagreement)| ≤ ε ∧
    (1 - C.leftError) * (1 - C.rightError) - ε ≤ (μ.map read).real reportsCorrect) ∧
  CommonConstants K μ (fun ω ↦ (read ω).2.1) (fun ω ↦ (read ω).2.2) ∧
  (ε < (1 - C.disagreement) / 2 → 0 < (μ.map read).real reportsOne)

end
end MindFormal.A891RecordCoexistence
