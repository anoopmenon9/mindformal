import MindFormal.Example.A695LogicPaper.InferenceMargins
import MindFormal.Example.A695LogicPaper.ShortQueryEvent
import MindFormal.Example.A695LogicPaper.AtParameter
import MindFormal.Example.A695LogicPaper.TeachingRead

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Inferences
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal
namespace Bank
variable {allow : ℝ} (A : Bank allow)

def read (j : Fin 3) : HorizonTime (NativeRead.horizon A.C:ℝ) :=
  ⟨A.C.T+A.C.J.Lq+A.duration j,
    add_nonneg (add_nonneg A.C.T.coe_nonneg A.C.J.Lq.coe_nonneg) (A.duration_pos j).le,
    by simpa only [NativeRead.horizon,NNReal.coe_add,A.query_H,NNReal.coe_one,add_comm] using
      add_le_add_left (A.duration_le_one j) ((A.C.T:ℝ)+A.C.J.Lq)⟩

theorem teaching_before_end :
    0 ≤ A652Semantic.teachingTime A.C.P.activity.ν ∧
      A652Semantic.teachingTime A.C.P.activity.ν+1/24 ≤ NativeRead.horizon A.C := by
  have hi : A.C.P.activity.ν⁻¹ < (1/2:ℝ) := A.fast_activity.trans_le (by norm_num)
  have hl : Real.log (2:ℝ) ≤ 1 := by
    convert Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2) using 1
    norm_num
  have ht : A652Semantic.teachingTime A.C.P.activity.ν < 1/2 := by
    exact (div_le_div_of_nonneg_right hl A.C.P.activity.ν_pos.le).trans_lt
      (by simpa only [one_div] using hi)
  have hTH : A.C.T ≤ NativeRead.horizon A.C :=
    (le_add_of_nonneg_right A.C.J.Lq.coe_nonneg).trans
      (le_add_of_nonneg_right A.C.J.H.coe_nonneg)
  exact ⟨(A652Semantic.teachingTime_pos A.C.P.activity.ν_pos).le,by
    have hh : (A.C.T:ℝ) ≤ NativeRead.horizon A.C := by exact_mod_cast hTH
    linarith [A.training_time]⟩

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (clock : ClockRealization B 10 (generator.markLaw 10 (by norm_num) rate_cap))

def trialInput (i : Fin 4) : Ω → ℝ → Fin 4 → ℝ :=
  RandomVectorProgram.input B 10 _ clock A.C.D.U A.C.J.Lq
    (NativeRead.episodeCap A.C) A.C.T 0 (fun _ ↦ Pi.single (premise i) A.C.P.activity.σ)

def trialWorld (i : Fin 4) : ConstructedWorld (mind A.C.P) B :=
  NativeRead.world B generator occupancy 10 (by norm_num) rate_cap clock A.C 0
    (Pi.single (premise i) A.C.P.activity.σ)
    (NativeRead.single_nonneg A.C (premise i)) (NativeRead.single_le A.C (premise i))

def neutralTrial (i : Fin 4) :=
  experimentWorld A.C.P B hB (NativeRead.horizon A.C) (A.trialWorld B clock i)

def nativeTrial (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (i : Fin 4) :=
  Live.liveExperiment A.C.P ε A.alpha he he1 A.alpha_pos B hB
    (NativeRead.horizon A.C) (A.trialWorld B clock i)

theorem trialWorld_input (i : Fin 4) (ω : Ω) (t : ℝ) (h) :
    (A.trialWorld B clock i).world t h ω=A.trialInput B clock i ω t := rfl

theorem trialInput_bounds (i : Fin 4) (ω : Ω) (t : ℝ) :
    0 ≤ A.trialInput B clock i ω t ∧
      ‖A.trialInput B clock i ω t‖ ≤ max A.C.D.U A.C.P.activity.σ := by
  have hU := A.C.D.U_pos
  have hσ := A.C.P.activity.σ_pos
  constructor
  · intro k
    dsimp only [trialInput,RandomVectorProgram.input]
    split_ifs
    · dsimp only [trainInput,portSignal]
      split_ifs <;> positivity
    · exact le_rfl
    · exact NativeRead.single_nonneg A.C (premise i) k
  · apply (pi_norm_le_iff_of_nonneg (hU.le.trans (le_max_left _ _))).mpr
    intro k
    dsimp only [trialInput,RandomVectorProgram.input]
    split_ifs
    · dsimp only [trainInput,portSignal]
      split_ifs <;> simp only [Real.norm_eq_abs,abs_of_nonneg hU.le,abs_zero]
      · exact le_max_left _ _
      · exact hU.le.trans (le_max_left _ _)
    · simpa only [Pi.zero_apply,norm_zero] using hU.le.trans (le_max_left _ A.C.P.activity.σ)
    · rw [Real.norm_eq_abs,abs_of_nonneg (NativeRead.single_nonneg A.C (premise i) k)]
      exact (NativeRead.single_le A.C (premise i) k).trans (le_max_right _ _)

end Bank
end
end MindFormal.A695LogicPaper.Inferences
