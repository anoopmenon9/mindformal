import MindFormal.Chapters.Ch16.A695LogicPaper.PaperLiteralScore

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set MeasureTheory A595Paper PrivatePaper RandomInput BooleanArithmetic IntegerProgram

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  [Countable Y] [MeasurableSingletonClass Y]
  (E : StateExperiment Ω (viewCount Symbol+4) 2 Unit Unit
    (PageFamily.Coord (viewCount Symbol+4))) (F : Execution)

def actualWords (registers : Fin 2 → ℕ) (ω : Ω) : Fin 2 → ℕ :=
  fun i ↦ committedInteger E F ω (registers i)

def idealWords (registers : Fin 2 → ℕ) : Fin 2 → ℕ :=
  fun i ↦ evaluate F.arithmetic.commands F.arithmetic.input (registers i)

theorem actual_words_measurable (registers : Fin 2 → ℕ) :
    Measurable (actualWords E F registers) := by
  apply Measurable.of_eval
  intro i
  exact committed_read_measurable E F.initial
    (drawDecode bitGlyph (.write 1 (F.initial.view 1)) RandomInput.table)
    (fun s ↦ tapeIntegers F.arithmetic s (registers i))

def receiptScore (registers : Fin 2 → ℕ) (record : Ω → Y)
    (score : (Fin 2 → ℕ) → Y → ℝ) (ω : Ω) : ℝ :=
  score (actualWords E F registers ω) (record ω)

/-- Scoring actual native submissions is measurable and bounded on failed
branches too. The scorer is ordinary game arithmetic on literal words. -/
theorem receipt_score_integrable (registers : Fin 2 → ℕ) (record : Ω → Y)
    (hm : Measurable record) (score : (Fin 2 → ℕ) → Y → ℝ) (R : ℝ)
    (hb : ∀ w y,0 ≤ score w y ∧ score w y ≤ R) :
    Integrable (receiptScore E F registers record score) E.ground.μ := by
  let := E.ground.probability
  have hs : Measurable (fun p : (Fin 2 → ℕ) × Y ↦ score p.1 p.2):=
    measurable_of_countable _
  refine ⟨(hs.comp ((actual_words_measurable E F registers).prodMk hm)).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C:=R) (Filter.Eventually.of_forall fun ω ↦ ?_)⟩
  simpa only [receiptScore,Real.norm_eq_abs,abs_of_nonneg (hb _ _).1] using
    (hb (actualWords E F registers ω) (record ω)).2

omit [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y] in
/-- The score agrees with its completed-act reference on the intersection
of every participant's complete native agreement event. No independence or
successful native outcome is supplied by the world. -/
theorem receipt_score_agreement (registers : Fin 2 → ℕ) (record : Ω → Y)
    (score : (Fin 2 → ℕ) → Y → ℝ) (ideal : Y) (ω : Ω)
    (hf : committedAgreement E F ω) (ho : record ω=ideal) :
    receiptScore E F registers record score ω=score (idealWords F registers) ideal := by
  have hw : actualWords E F registers ω=idealWords F registers:=
    funext fun i ↦ hf (registers i)
  unfold receiptScore
  rw [hw,ho]

end
end MindFormal.A695LogicPaper.PaperGames
