import MindFormal.Chapters.Ch16.A695LogicPaper.PaperPaidExecution
import MindFormal.Run.A695LogicPaper.PaperAdaptedHistory
import MindFormal.Tools.A695LogicPaper.PaperGameBilling

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic
open IntegerProgram GenericPaper
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def tapeIntegers (A : Arithmetic) (s : Tape Symbol) : ℕ → ℕ :=
  readWords A.width A.compiled.placement.words (readMemory A.program.description s)

variable (E : StateExperiment Ω (viewCount Symbol+4) 2 Unit Unit
  (PageFamily.Coord (viewCount Symbol+4))) (F : Execution)
local notation "decode" => drawDecode bitGlyph
  (A595Paper.Command.write 1 (F.initial.view 1)) RandomInput.table

def literalScore (score : (ℕ → ℕ) → ℝ) (ω : Ω) : ℝ :=
  score (tapeIntegers F.arithmetic (committedPaper E F.initial decode ω))

/-- All finite integer strings, including malformed and late ones, are
arguments of the bounded predeclared scorer. Measurability is derived from
the native history rather than imposed on the infinite tape. -/
theorem literal_score_measurable (score : (ℕ → ℕ) → ℝ) :
    Measurable (literalScore E F score) :=
  committed_read_measurable E F.initial decode (fun s ↦ score (tapeIntegers F.arithmetic s))

theorem literal_score_agreement (score : (ℕ → ℕ) → ℝ) (ω : Ω)
    (h : committedAgreement E F ω) :
    literalScore E F score ω=score (evaluate F.arithmetic.commands F.arithmetic.input) := by
  apply congrArg score
  funext r
  exact h r

theorem literal_score_integrable (score : (ℕ → ℕ) → ℝ) (R : ℝ)
    (hb : ∀ w,0 ≤ score w ∧ score w ≤ R) : Integrable (literalScore E F score) E.ground.μ := by
  let := E.ground.probability
  refine ⟨(literal_score_measurable E F score).aestronglyMeasurable,?_⟩
  apply HasFiniteIntegral.of_bounded (C:=R)
  exact Filter.Eventually.of_forall fun ω ↦ by
    simpa only [literalScore,Real.norm_eq_abs,abs_of_nonneg (hb _).1] using
      (hb (tapeIntegers F.arithmetic (committedPaper E F.initial decode ω))).2

/-- The finite requested opponent words are available in the filtration
at that opponent's actual deadline. A later payment may use these records. -/
theorem committed_finite_adapted (registers : Fin 2 → ℕ) :
    @Measurable Ω (Fin 2 → ℕ) (E.ground.filtration E.horizon) _
      (fun ω i ↦ committedInteger E F ω (registers i)) := by
  exact (@measurable_pi_iff Ω (Fin 2) (fun _ ↦ ℕ)
    (E.ground.filtration E.horizon) (fun _ ↦ inferInstance) _).mpr (fun i ↦
    (history_read_measurable F.initial decode (fun s ↦
    tapeIntegers F.arithmetic s (registers i))).comp
      (actionPast_measurable.comp (measurable_const.prodMk
        (actual_history_adapted E E.horizon false))))

end
end MindFormal.A695LogicPaper.PaperGames
