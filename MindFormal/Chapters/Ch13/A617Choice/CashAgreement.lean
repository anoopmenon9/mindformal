import MindFormal.Run.A617Choice.Agreement
import MindFormal.Chapters.Ch13.A617Choice.Prospect
import MindFormal.Chapters.Ch13.A617Choice.ConditionalPairs
import MindFormal.Chapters.Ch13.DescribedAgreement
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld
open scoped NNReal

theorem changed_prompt_pool :
    pool (1 / 10 : ℝ) ![1 / 4, 17 / 50, 31 / 100] = 1 ∧
    normalizedTarget (1 / 10 : ℝ) (1 / 10) ![1 / 4, 17 / 50, 31 / 100] 0 = 15 / 100 ∧
    normalizedTarget (1 / 10 : ℝ) (1 / 10) ![1 / 4, 17 / 50, 31 / 100] 1 = 24 / 100 ∧
    (1 / 10 : ℝ) + 31 / 100 = 41 / 100 := by
  norm_num [pool, normalizedTarget, Fin.sum_univ_succ]

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : Bool → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : Bool → A} {H : Bool → ℝ≥0}

/-- The exact printed changed-target comparison. Port zero denotes the
first option in the unchanged arm and the second in the changed arm.
Primitive full native read calibration, releases, deadlines and all
unoffered guards are retained by BinaryHeldRead. The finite error margin
is paid in both arms. No new acquisition or successful history is data. -/
theorem changed_prompt_native
    (T : ∀ b, A595Finite.Template (E b) (a b) (H b))
    (D : ∀ b, BinaryHeldRead (T b).comparison) (slot : Bool → ℕ)
    (target₀ : ∀ b, (D b).target ((D b).port 0) = if b then 24 / 100 else 20 / 100)
    (target₁ : ∀ b, (D b).target ((D b).port 1) = if b then 15 / 100 else 20 / 100)
    (need₀ : ∀ b, (D b).need ((D b).port 0) = if b then 12 / 100 else 10 / 100)
    (need₁ : ∀ b, (D b).need ((D b).port 1) = if b then 10 / 100 else 12 / 100)
    (error : ∀ b, (D b).error < 1 / 100)
    (released : ∀ b ω, ω ∈ (T b).parameters.stream →
      (E b).observed.nativeRelease (H b) ω (a b) (D b).clock (slot b) = 0)
    (deadline : ∀ b, (D b).need ((D b).port 0) + (D b).error <
      held (D b).ν ((D b).target ((D b).port 0)) (H b)) :
    PairConclusion T id D slot := by
  apply held_battery T id D slot released deadline
  intro b
  rw [target₀, target₁, need₀, need₁]
  have he := error b
  cases b <;> norm_num only [Bool.false_eq_true, ite_false, ite_true] <;> nlinarith

/-- 16.25.13: agreement consumes the same complete continuation, both
native clocks, actual local reads and pause rules. The unchanged monotone
amount comparator then gives exactly the signed cash/direct direction.
The full timed record law covers repeated questions and deferral without
resetting history. The printed (.20,.20) versus (.15,.24) comparison is
carried to the two actual native winners on the joint F1 event with all
finite path margins paid. Its complete-pool feasibility retains .41 of
floor and other support. This is conditional comparison, not acquisition
of a newly prepared participant or a universal price/choice identity. -/
@[clause "16.25" 13]
theorem result_16_25_13_L621 :
    Proven (@continuation_record_law) ∧ Proven (@DescribedChoice.monotone_mean_agreement) ∧
    Proven (@changed_prompt_native) ∧ Proven changed_prompt_pool :=
  ⟨@continuation_record_law, @DescribedChoice.monotone_mean_agreement,
    @changed_prompt_native, changed_prompt_pool⟩

end
end MindFormal.A617Choice
