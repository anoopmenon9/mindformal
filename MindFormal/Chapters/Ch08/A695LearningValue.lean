import MindFormal.Run.A695LearningValue.Mean
import MindFormal.Chapters.Ch08.A695LearningValue.BankPacket
import MindFormal.Chapters.Ch08.A695LearningValue.DirectClause
import MindFormal.Chapters.Ch08.A695LearningValue.NeutralBank
import MindFormal.Chapters.Ch08.A695LearningValue.AttentionHistories
import MindTag

set_option linter.style.header false
set_option linter.unusedFintypeInType false

namespace MindFormal.A695LearningValue
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- P: 13.20.9, necessary stationary mean conditions. H: a supplied
complete native run, activity-floor reflection, stationary coordinate and
writer laws, the displayed finite moments, and true original II/III
martingales as printed. C: both full gain-weighted relation writers and
every value kind/horizon balance inside their actual joint expectations;
activity retains the floor's nonnegative mean push and traces have mean
activity. C1 bounds I's original noise row, deriving its genuine centered
mean by UI; D4's original row is zero. Stationarity alone does not center
noise. No solved stationary mean, independence or existence is asserted. -/
@[clause "13.20" 9]
theorem result_13_20_9_L698 (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (h : StationaryConditions E a)
    (hW : ∀ i j, Martingale
      (CountableScopeRepair.CompleteProjection.coordinateInnovation E a (.inl (i, j))) ℱ μ)
    (hv : ∀ i b v, Martingale
      (CountableScopeRepair.CompleteProjection.coordinateInnovation E a
        (.inr (.inr (.inl (i, b, v))))) ℱ μ) :
    (∀ i j, (∫ ω, CountableScopeRepair.CompleteProjection.writer E a 0 ω
      (.inl (i, j)) ∂μ) = 0) ∧
    (∀ i b v, (∫ ω,
      (E.observed.member a).drift.presence (mindTrace (E.observed.path a 0 ω) i) *
      (E.observed.member a).drift.response
        (assembledResidual (E.observed.member a).drift (E.observed.input 0 ω a)
          (E.observed.path a 0 ω) v) b ∂μ) = 0) ∧
    (∀ i, (E.observed.member a).activity.ν *
      ((∫ ω, nativeTarget E a i 0 ω ∂μ) -
        ∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ) +
        (∫ ω, E.normal.lower a 1 ω (.inr (.inl i)) ∂μ) = 0) ∧
    (∀ i, 0 ≤ ∫ ω, E.normal.lower a 1 ω (.inr (.inl i)) ∂μ) ∧
    (∀ i l, (∫ ω, mindTrace (E.observed.path a 0 ω) i l ∂μ) =
      ∫ ω, mindActivity (E.observed.path a 0 ω) i ∂μ) := by
  have hc := centered_of_writer_martingales E a h hW hv
  exact ⟨(stationary_writers E floor a hc).1, (stationary_writers E floor a hc).2,
    stationary_activity E floor a hc, stationary_floor_nonnegative E a,
    stationary_trace E floor a hc⟩

end
end MindFormal.A695LearningValue
