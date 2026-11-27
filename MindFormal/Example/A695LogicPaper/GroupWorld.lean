import MindFormal.Example.A695LogicPaper.GroupBank
import MindFormal.Example.A695LogicPaper.AtParameter

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable {G J m : ℕ} [NeZero G] [NeZero J] {allow : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord (G*J))) (hB : CompletedEquationGround B)
    (A : Bank G J m allow)
    (clock : ClockRealization B ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩
      ((generator (G := G) (J := J) A.fast_pos A.slow_pos).markLaw
        (A.fast+A.slow) (add_pos A.fast_pos A.slow_pos) (rate_cap A.fast_pos A.slow_pos)))

def wordInput (w : Word G J m) : Ω → ℝ → Port G J → ℝ :=
  RandomVectorProgram.input B ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩ _
    clock A.C.D.U A.C.J.Lq
    (NativeRead.episodeCap A.C) A.C.T 0 (fun _ ↦ display A.C.P.activity.σ (wordSet w))

def wordWorld (w : Word G J m) : ConstructedWorld (mind A.C.P) B :=
  NativeRead.world B _ _ ⟨A.fast+A.slow,(add_pos A.fast_pos A.slow_pos).le⟩
    (add_pos A.fast_pos A.slow_pos)
    (rate_cap A.fast_pos A.slow_pos) clock A.C 0 (display A.C.P.activity.σ (wordSet w))
    (display_nonneg A.C.P.activity.σ_pos.le _) (display_le A.C.P.activity.σ_pos.le _)

def wordExperiment (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) (w : Word G J m) :=
  Live.liveExperiment A.C.P ε A.alpha he he1 A.alpha_pos B hB (NativeRead.horizon A.C)
    (wordWorld B A clock w)

theorem wordWorld_input (w : Word G J m) (ω : Ω) (t : ℝ) (h) :
    (wordWorld B A clock w).world t h ω=wordInput B A clock w ω t := rfl

theorem wordInput_bounds (w : Word G J m) (ω : Ω) (t : ℝ) :
    0 ≤ wordInput B A clock w ω t ∧
      ‖wordInput B A clock w ω t‖ ≤ max A.C.D.U A.C.P.activity.σ := by
  have hU := A.C.D.U_pos
  have hσ := A.C.P.activity.σ_pos
  constructor
  · intro i
    dsimp only [wordInput,RandomVectorProgram.input]
    split_ifs
    · dsimp only [trainInput,portSignal]
      split_ifs <;> positivity
    · exact le_rfl
    · exact display_nonneg hσ.le _ i
  · apply (pi_norm_le_iff_of_nonneg (hU.le.trans (le_max_left _ _))).mpr
    intro i
    dsimp only [wordInput,RandomVectorProgram.input]
    split_ifs
    · dsimp only [trainInput,portSignal]
      split_ifs <;> simp only [Real.norm_eq_abs,abs_of_nonneg hU.le,abs_zero]
      · exact le_max_left _ _
      · exact hU.le.trans (le_max_left _ _)
    · simpa only [Pi.zero_apply,norm_zero] using hU.le.trans (le_max_left _ A.C.P.activity.σ)
    · rw [Real.norm_eq_abs,abs_of_nonneg (display_nonneg hσ.le _ i)]
      exact (display_le hσ.le _ i).trans (le_max_right _ _)

end
end MindFormal.A695LogicPaper.Grouped
