import MindFormal.Run.CompanionSharedEvidence.ReportMargins
import MindFormal.Tools.A641Awareness.TransferLogic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CompanionSharedEvidence
noncomputable section
open MeasureTheory Set GroupsWorld A630NativeMargins
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The exact holds of CM4--CM5, confined to the named copier. III is
unrestricted: the native output happens to be value-blind, not frozen. -/
def CM5Corner
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (H : ℝ≥0) (a : A) (m : ℝ) : Prop :=
  0 < m ∧ (∀ surprise, (E.observed.member a).drift.gain surprise = m) ∧
  (∀ ω t, t ≤ H → ∀ i, E.observed.rawMode t ω a i = 0) ∧
  (∀ z, (E.observed.member a).reads.output z = z.val.1)

/-- Two full copier certificates give the joint report price by coupling,
without independence of acquired states or actual errors. Their deadlines
include missing reports, and the certificate budgets include acquisition
and the live query writes. The fair source/reception law is declared before
copying, rather than inferred from the result. -/
theorem copier_joint_bill
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (D : FiniteInstrument (X := ReportWorld) (I := Bool) E.observed)
    (received : Ω → BinaryReception.World) (hr : Measurable received)
    (C : BinaryReception) (channel : μ.map received = C.law)
    (source : ∀ ω, (D.read ω).1 = (received ω).1)
    (q₁ q₂ : ℝ)
    (left : μ.real {ω | (D.read ω).2.1 ≠ some (received ω).2.1} ≤ q₁)
    (right : μ.real {ω | (D.read ω).2.2 ≠ some (received ω).2.2} ≤ q₂) :
    Page.totalVariation (μ.map D.read) C.reportLaw ≤ q₁+q₂ := by
  let bad₁ := {ω | (D.read ω).2.1 ≠ some (received ω).2.1}
  let bad₂ := {ω | (D.read ω).2.2 ≠ some (received ω).2.2}
  have h₁ : MeasurableSet bad₁ := by
    apply (measurableSet_eq_fun
      ((measurable_of_countable (fun x : ReportWorld ↦ x.2.1)).comp D.measurable_read)
      ((measurable_of_countable (fun x : BinaryReception.World ↦ some x.2.1)).comp hr)).compl
  have h₂ : MeasurableSet bad₂ := by
    apply (measurableSet_eq_fun
      ((measurable_of_countable (fun x : ReportWorld ↦ x.2.2)).comp D.measurable_read)
      ((measurable_of_countable (fun x : BinaryReception.World ↦ some x.2.2)).comp hr)).compl
  have bad : μ.real (bad₁ ∪ bad₂) ≤ q₁+q₂ :=
    (measureReal_union_le _ _).trans (add_le_add left right)
  have price : 1-(q₁+q₂) ≤ μ.real (bad₁ ∪ bad₂)ᶜ := by
    have sum := probReal_add_probReal_compl (μ := μ) (h₁.union h₂)
    linarith
  have ideal : μ.map (completeReport ∘ received) = C.reportLaw := by
    rw [← Measure.map_map (measurable_of_countable completeReport) hr,channel]
    rfl
  rw [← ideal]
  apply A641Awareness.coupled_labels_tv μ (bad₁ ∪ bad₂)ᶜ (h₁.union h₂).compl
    D.read (completeReport ∘ received) D.measurable_read
    ((measurable_of_countable completeReport).comp hr) price
  intro ω hω
  have good := not_or.mp hω
  have hl : (D.read ω).2.1 = some (received ω).2.1 := not_ne_iff.mp good.1
  have hg : (D.read ω).2.2 = some (received ω).2.2 := not_ne_iff.mp good.2
  exact Prod.ext (source ω) (Prod.ext hl hg)

end
end MindFormal.CompanionSharedEvidence
