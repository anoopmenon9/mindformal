import MindFormal.Run.A672Repairs.CalibratedMenu
import MindFormal.Tools.A672Repairs.StrategicLaw

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A641Awareness FiniteDecision
open scoped NNReal BigOperators

variable {Ω X Mark R Θ M Act A J : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Mark] [StandardBorelSpace Mark] [Nonempty Mark]
  [MeasurableSpace R] [Fintype Θ] [Fintype M] [Fintype Act] [Fintype A]
  [MeasurableSpace Θ] [MeasurableSpace M] [MeasurableSpace Act]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- The source's supplied finite strategic corner. X contains each tested
history and its type/report/deviation. The prior and implemented mixing are
reads of the SAME conditional native record kernel; the benchmark utilities
are expected evaluations of the SAME delivered record and fixed criterion.
Every report/action deviation has its actual full-III calibrated menu.
No equilibrium, acquired calibration, winning event or record-law equality
is assumed. Zero-probability beliefs and responses remain supplied data. -/
structure StrategicCorner
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (code : E.observed.InputCoding) (enter : Ω → X) (entry : Ω → ℝ≥0)
    (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark) (entryBefore deadlineClosed : Bool)
    (operational : OfferRecord A N n V Λ Mark → R)
    (G : X → StrategicBenchmark Θ M Act)
    (delivery : X → Kernel (Θ × M × Act) R) (criterion : R → ℝ × ℝ) where
  enterMeasurable : Measurable enter
  entryMeasurable : Measurable entry
  exitMeasurable : Measurable exit
  marksMeasurable : Measurable marks
  operationalMeasurable : Measurable operational
  criterionMeasurable : Measurable criterion
  typeLabel : R → Θ
  messageLabel : R → M
  actionLabel : R → Act
  typeMeasurable : Measurable typeLabel
  messageMeasurable : Measurable messageLabel
  actionMeasurable : Measurable actionLabel
  senderContext : X → Θ → X
  receiverContext : X → M → X
  priorMix : ∀ x,choiceWeight
    (E.observed.offerKernel code enter entry exit marks entryBefore deadlineClosed x)
    (typeLabel ∘ operational)=(G x).prior
  senderMix : ∀ x θ,choiceWeight
    (E.observed.offerKernel code enter entry exit marks entryBefore deadlineClosed (senderContext x θ))
    (messageLabel ∘ operational)=(G x).sender θ
  receiverMix : ∀ x m,choiceWeight
    (E.observed.offerKernel code enter entry exit marks entryBefore deadlineClosed (receiverContext x m))
    (actionLabel ∘ operational)=(G x).receiver m
  deliveryLabels : ∀ x θ m a,∀ᵐ r ∂delivery x (θ,m,a),
    typeLabel r=θ ∧ messageLabel r=m ∧ actionLabel r=a
  senderIntegrable : ∀ x θ m a,Integrable (fun r ↦ (criterion r).1) (delivery x (θ,m,a))
  receiverIntegrable : ∀ x θ m a,Integrable (fun r ↦ (criterion r).2) (delivery x (θ,m,a))
  senderUtility : ∀ x θ m a,(G x).senderUtility θ m a=∫ r,(criterion r).1 ∂delivery x (θ,m,a)
  receiverUtility : ∀ x θ m a,(G x).receiverUtility θ m a=∫ r,(criterion r).2 ∂delivery x (θ,m,a)
  horizon : X → ℝ≥0
  senderMember : X → Θ → M → A
  receiverMember : X → M → Act → A
  senderMenu : ∀ x θ (report : M) ω,enter ω=senderContext x θ → CalibratedMenu E.observed (horizon x)
    (senderMember x θ report) ω (deliveredSender (G x) (delivery x) criterion θ)
  receiverMenu : ∀ x m (deviation : Act) ω,enter ω=receiverContext x m → CalibratedMenu E.observed (horizon x)
    (receiverMember x m deviation) ω (deliveredReceiver (G x) (delivery x) criterion m)

variable (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (code : E.observed.InputCoding) (enter : Ω → X) (entry : Ω → ℝ≥0)
  (exit : Ω → WithTop ℝ≥0) (marks : Ω → Mark) (entryBefore deadlineClosed : Bool)
  (operational : OfferRecord A N n V Λ Mark → R) (G : X → StrategicBenchmark Θ M Act)
  (delivery : X → Kernel (Θ × M × Act) R) (criterion : R → ℝ × ℝ)
  (h : StrategicCorner E code enter entry exit marks entryBefore deadlineClosed operational G delivery criterion)
include h

theorem StrategicCorner.senderScore :
    ∀ x θ,deliveredSender (G x) (delivery x) criterion θ=(G x).senderScore θ := by
  intro x θ
  funext m
  unfold deliveredSender StrategicBenchmark.senderScore
  congr 1
  funext a
  exact (h.senderUtility x θ m a).symm

theorem StrategicCorner.receiverScore :
    ∀ x m,deliveredReceiver (G x) (delivery x) criterion m=(G x).receiverScore m := by
  intro x m
  funext a
  unfold deliveredReceiver StrategicBenchmark.receiverScore
  congr 1
  funext θ
  exact (h.receiverUtility x θ m a).symm

end
end MindFormal.A672Repairs
