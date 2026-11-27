import MindFormal.Chapters.Ch12.A617Judgment.Likelihood
import MindFormal.Chapters.Ch12.A617Judgment.Association
import MindFormal.Chapters.Ch12.A617Judgment.Links
import MindFormal.Chapters.Ch12.A617Judgment.Elapsed
import MindFormal.Chapters.Ch12.A617Judgment.Five
import MindFormal.Chapters.Ch12.A617Judgment.Signed
import MindFormal.Chapters.Ch12.A617Judgment.Finite
import MindFormal.Chapters.Ch12.A617Judgment.Stationary
import MindFormal.Chapters.Ch12.A617Judgment.Regression
import MindFormal.Chapters.Ch12.A617Judgment.Reflected
import MindFormal.Chapters.Ch12.A617Judgment.References
import MindFormal.Chapters.Ch12.A617Judgment.Specificity
import MindFormal.Chapters.Ch12.A617Judgment.Directions
import MindTag
import MindFormal.Chapters.Ch12.A617Judgment.Calibration
import MindFormal.Chapters.Ch12.A617Judgment.Bayes
import MindFormal.Chapters.Ch12.A617Judgment.Distractor
import MindFormal.Chapters.Ch12.A617Judgment.Innovation
import MindFormal.Chapters.Ch12.A617Judgment.Pulse
import MindFormal.Chapters.Ch12.A617Judgment.PulseOrder
import MindFormal.Chapters.Ch12.A617Judgment.Support
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld CalibrationScale CalibrationTransfer
open scoped NNReal BigOperators

variable {Ω A J D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 15.17.4; L620. P: the complete original-noise experiment, truthful
interpreted events, and one fixed positive activity unit. H: no acquisition,
stationary law or successful response is supplied. C: the complete native
signed residual, with actual activity lag, all supports, clipping, writers,
focus and causal returns, is equivalent to each of upward error, equality
and reversal on every compatible branch. The explicit settled support
comparisons use g=1/20, chi=1/2 and rare probability1/10, keeping its support
and the background fixed: competing supports0,8,10,18 respectively give
upward error, disappearance, active reversal and clipped reversal. Thus the
countercases lie in0<g<1. They assert no acquisition or finite noisy response;
no additional source acquisition obligation or mean-zero premise is added. -/
@[clause "15.17" 4]
theorem result_15_17_4_L620
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) {χ : ℝ} (hχ : 0 < χ) (label : D → Fin (N a)) (F : InterpretedEvents μ D) :
    SignedConclusions E a χ label F ∧
      (let g : ℝ := 1 / 20
       let unit : ℝ := 1 / 2
       let p : ℝ := 1 / 10
       let Z := fun (c : ℝ) (b : Bool) ↦ if b then (1 : ℝ) else c
       0 < g ∧ g < 1 ∧ 0 < unit ∧ 0 < p ∧ p < 1 / 2 ∧
         normalizedTarget 1 g (Z 0) true / unit > p ∧
         normalizedTarget 1 g (Z 8) true / unit = p ∧
         normalizedTarget 1 g (Z 10) true / unit < p ∧
         0 < normalizedTarget 1 g (Z 10) true ∧
         normalizedTarget 1 g (Z 18) true / unit < p ∧
         normalizedTarget 1 g (Z 18) true = 0) :=
  ⟨signed_conclusions E a hχ label F, positive_cutoff_countercases⟩

end
end MindFormal.A617Judgment
