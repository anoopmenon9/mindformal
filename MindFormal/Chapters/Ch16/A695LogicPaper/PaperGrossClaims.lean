import MindFormal.Tools.A695LogicPaper.PaperGameAlgebra
import MindFormal.Tools.A695LogicPaper.PaperPrograms
import MindFormal.Chapters.Ch16.A695LogicPaper.PaperNativeBattery
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open IntegerProgram Set MeasureTheory A595Paper

theorem zero_equilibrium {γ z : ℝ} (hγ : γ<1) : (1-γ)*z=0 ↔ z=0 := by
  have hn : 1-γ≠0:=by linarith
  simp only [mul_eq_zero,hn,false_or]

theorem forecast_positive {h z : ℝ} (hh : 0<h) (hz : 0<z) (d : ℕ) :
    0<forecast h z d:=mul_pos hz (pow_pos hh d)

/-- A performed finite-depth loser supplements, rather than replaces,
the equilibrium-zero comparison. It has five retained rational forecasts. -/
theorem exact_finite_depth :
    forecast (responseFactor 3 (2/3)) 35 5=5120/2401 ∧
    closenessLoss 3 (2/3) 20 (forecast (responseFactor 3 (2/3)) 35 5)=6150400/117649 ∧
    closenessLoss 3 (2/3) 20 (forecast (responseFactor 3 (2/3)) 35 5)-
      closenessLoss 3 (2/3) 20 20=8294000/1058841 ∧
    (7 : ℝ)<8294000/1058841 := by
  norm_num [forecast,responseFactor,closenessLoss]

/-- The actual declared finite programs: one unpruned multiplication
sequence, its simple/zero/diagnostic outputs, and both centipede diagnostics. -/
def grossArithmetic (d : ℕ) (i : Fin 4) : Arithmetic :=
  if i=0 then closenessArithmetic d true
  else if i=1 then closenessArithmetic 0 true
  else if i=2 then centipedeArithmetic false else centipedeArithmetic true

/-- The prepared arithmetic family has one positive-noise native member
before the entire finite comparison. The conditional joint event pays every
participant's complete interpreter prefix. Its agreement identifies literal
V-written words, not an imposed successful command stream or desired winner. -/
theorem gross_native_records {Ω : Type*} [MeasurableSpace Ω]
    (ground : EquationGround Ω (PageFamily.Coord (A595Paper.viewCount RandomInput.Symbol+4)))
    (complete : CompletedEquationGround ground) (d : ℕ)
    (v : Fin 4 → Fin (A595Paper.viewCount RandomInput.Symbol+4) → PageFamily.Values)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (P : PrivatePaper.EnvelopeParameters (A595Paper.viewCount RandomInput.Symbol))
      (σs : ℝ) (hs : P.parameters.σ ≤ σs),
      InstanceAdmission (PrivatePaper.drawMind P σs) ∧
      P.parameters.κ=gameDelivery (A595Paper.viewCount RandomInput.Symbol) ∧
      0<P.parameters.σ ∧ 0<σs ∧
      (∀ i,MeasurableSet {ω | arithmeticAgreement P σs hs ground complete (v i)
        (Execution.ordinary (grossArithmetic d i)) ω}) ∧
      ∀ B : Set Ω,MeasurableSet[ground.filtration 0] B →
        ground.μ.real (B ∩ ⋃ i,{ω | ¬arithmeticAgreement P σs hs ground complete (v i)
          (Execution.ordinary (grossArithmetic d i)) ω}) ≤ ε*ground.μ.real B :=
  finite_native_execution ground complete (fun i ↦ Execution.ordinary (grossArithmetic d i)) v hε

end
end MindFormal.A695LogicPaper.PaperGames

namespace MindFormal.A695LogicPaper

/-- 19.58.4. CRG.1--3 at their full finite-game scope: collecting the
own-number term, dependent finite opponent laws and nearest-menu choice,
strict recursion mismatch on each side of the prescribed best level, the
five exact rational losses and zero-equilibrium distinction, both centipede
conditional averages/strict thresholds and all displayed terminal gaps.
The literal binary programs retain every intermediate forecast and the four
backward comparisons; their finite positive-noise joint native execution is
constructed. Correct gross arithmetic alone asserts no net-return gain. -/
@[clause "19.58" 4]
theorem result_19_58_4_L696 :
    (type_of% @PaperGames.response_factor_bounds) ∧
    (type_of% @PaperGames.collected_loss) ∧
    (type_of% @PaperGames.random_opponent_expansion) ∧
    (type_of% @PaperGames.nearest_menu) ∧
    (type_of% @PaperGames.forecast_loss) ∧
    (type_of% @PaperGames.forecast_strict_decrease) ∧
    (type_of% @PaperGames.forecast_strict_increase) ∧
    (type_of% @PaperGames.exact_closeness) ∧
    (type_of% @PaperGames.zero_equilibrium) ∧
    (type_of% @PaperGames.forecast_positive) ∧
    (type_of% @PaperGames.exact_finite_depth) ∧
    (type_of% @PaperGames.centipede_conditional) ∧
    (type_of% @PaperGames.centipede_thresholds) ∧
    (type_of% @PaperGames.exact_centipede) ∧
    (type_of% @PaperGames.corrected_tie_cost) ∧
    (type_of% @PaperGames.closeness_retains) ∧
    (type_of% @PaperGames.closeness_diagnostic) ∧
    (type_of% @PaperGames.centipede_commands_correct) ∧
    (type_of% @PaperGames.finite_program_caps) ∧
    (type_of% @PaperGames.gross_native_records) :=
  ⟨@PaperGames.response_factor_bounds,@PaperGames.collected_loss,
    @PaperGames.random_opponent_expansion,@PaperGames.nearest_menu,
    @PaperGames.forecast_loss,@PaperGames.forecast_strict_decrease,
    @PaperGames.forecast_strict_increase,@PaperGames.exact_closeness,
    @PaperGames.zero_equilibrium,@PaperGames.forecast_positive,@PaperGames.exact_finite_depth,
    @PaperGames.centipede_conditional,@PaperGames.centipede_thresholds,
    @PaperGames.exact_centipede,@PaperGames.corrected_tie_cost,
    @PaperGames.closeness_retains,@PaperGames.closeness_diagnostic,
    @PaperGames.centipede_commands_correct,@PaperGames.finite_program_caps,
    @PaperGames.gross_native_records⟩

end MindFormal.A695LogicPaper
