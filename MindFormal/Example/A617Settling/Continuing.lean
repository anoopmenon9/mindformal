import MindFormal.Example.A617Settling.ResidualGainVariation
import MindFormal.Example.A617Settling.ResidualRecurrence
import MindFormal.Example.A617Settling.ResidualActReturn
import MindFormal.Example.A617Settling.BitResponse
set_option linter.style.header false

/-! The three continuing-learning conclusions on the same native family. -/
namespace MindFormal.A617Settling.Residual
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

def Continues (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) : Prop :=
  (∀ᵐ ω ∂G.μ, ∀ a : A,
    (∀ δ : ℝ≥0, 0 < δ → ∃ t : ℝ≥0, 0 < t ∧ t < δ ∧
      nativeGain ε hε G complete s a t ω ≠ nativeGain ε hε G complete s a 0 ω) ∧
    (∀ (c : Bool) (deadline : ℝ),
      ∃ (H : ℝ≥0) (j : ℕ) (t : ℝ) (i : Fin 1), deadline ≤ t ∧
        (((residualSegment ε hε G complete H s (residualSources G ω)).observe
          (residualSegment ε hε G complete H s (residualSources G ω)).path (a,c)).search j).event =
            some (t,i))) ∧
  (∀ (w : A595Continuing.GroupSource A) (H : ℝ≥0) (a : A) (m : ℕ)
      (r t : ℝ≥0) (i : Fin 1),
    ((((residualSegment ε hε G complete H s w).observe
      (residualSegment ε hε G complete H s w).path (a,false)).search m).event =
        some ((r : ℝ),i)) → r < t → t ≤ r + 2 → t < H →
    (1 / 2 : ℝ) ≤ |residualInput ε hε G complete s w a t 0 -
      residualInput ε hε G complete s w a r 0|) ∧
  (∀ (bits : A → Bool) (sender receiver : A),
    A595Continuing.received (toggleBit bits sender) receiver ≠
      A595Continuing.received bits receiver)

theorem native_continues (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) : Continues ε hε G complete s := by
  constructor
  · filter_upwards [ae_all_iff.mpr fun a : A ↦ native_gain_varies ε hε G complete s a,
      ae_all_iff.mpr fun a : A ↦ ae_native_recurrence ε hε G complete s a] with ω hg hr a
    exact ⟨hg a,hr a⟩
  · exact ⟨native_act_changes_input ε hε G complete s,received_toggle_ne⟩

end
end MindFormal.A617Settling.Residual
