import MindFormal.Example.A617Choice.TrainingProfileRun

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.ProfilePlan
noncomputable section
open Set MeasureTheory A617Judgment.Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ} {δ p : ℝ}
    (A : ProfilePlan z b δ p)

/-- Strictly positive continuing primary deliveries after preparation. -/
def restingInput : Fin (d + 3) → ℝ :=
  trainInput A.parameters 0 (fun _ _ ↦ A.t) 0

theorem restingInput_nonnegative : 0 ≤ A.restingInput :=
  train_nonnegative A.parameters le_rfl _ (fun _ _ ↦ A.t_pos.le) 0

theorem restingInput_primary (k : Fin 2) :
    A.restingInput (primaryPort d k) = A.parameters.dp * A.t :=
  train_input_primary A.parameters 0 _ 0 k

def inputBox (j : J) : ℝ :=
  1 + ∑ a : Fin d, ‖trainInput A.parameters (A.certificate j).U (A.recipe.reward j) a‖ +
    2 * ‖A.restingInput‖

theorem inputBox_nonnegative (j : J) : 0 ≤ A.inputBox j := by
  unfold inputBox
  positivity

theorem trainInput_le_box (j : J) (a : Fin d) :
    ‖trainInput A.parameters (A.certificate j).U (A.recipe.reward j) a‖ ≤ A.inputBox j := by
  have hs := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) ↦
    norm_nonneg (trainInput A.parameters (A.certificate j).U (A.recipe.reward j) i))
    (Finset.mem_univ a)
  unfold inputBox
  linarith [norm_nonneg A.restingInput]

theorem restingInput_le_box (j : J) : ‖A.restingInput‖ ≤ A.inputBox j := by
  have hs : 0 ≤ ∑ a : Fin d,
      ‖trainInput A.parameters (A.certificate j).U (A.recipe.reward j) a‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  unfold inputBox
  linarith [norm_nonneg A.restingInput]

def clockCut : ℕ := ⌈(A.horizon : ℝ)⌉₊ + 1

theorem clockCut_gt : (A.horizon : ℝ) < A.clockCut := by
  have hs := Nat.le_ceil (A.horizon : ℝ)
  change (A.horizon : ℝ) < (⌈(A.horizon : ℝ)⌉₊ + 1 : ℕ)
  norm_cast at *
  exact lt_of_le_of_lt hs (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (PageFamily.Coord (d + 3)))
    (clock : ClockSource B A.clockRate A.clockLaw)

def preparedWorld (j : J) : ConstructedWorld (mind A.parameters) B :=
  world B A.clockRate A.clockLaw clock A.parameters A.clockCut A.horizon 1
    (show 0 < (A.horizon : ℝ) from A.horizon_pos) A.clockCut_gt 0
    (trainInput A.parameters (A.certificate j).U (A.recipe.reward j))
    A.restingInput A.restingInput
    (train_nonnegative A.parameters (A.certificate j).U_pos.le _
      (fun k i ↦ ((A.certificate j).reward_bounds k i).1))
    A.restingInput_nonnegative A.restingInput_nonnegative
    (A.inputBox j) (A.inputBox_nonnegative j) (A.trainInput_le_box j)
    (A.restingInput_le_box j) (A.restingInput_le_box j) (A.certificate j).εA_pos

def preparedExperiment (hB : CompletedEquationGround B) (j : J) :=
  experiment B A.parameters hB A.horizon (A.preparedWorld B clock j)

theorem prepared_acquisition (hB : CompletedEquationGround B) (j : J) :
    let E := A.preparedExperiment B clock hB j
    (∀ ω, (E.supportHistory ω).state 0 = 0) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - p ≤ B.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧ ∀ i : Fin d,
        |drive A.parameters.ε₀ A.parameters.L A.parameters.εF 1 0
          (mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3)) - z j i| < δ ∧
        |1 - A.parameters.γ * mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 0 () +
          A.parameters.γ * mindValue ((E.supportHistory ω).state A.horizon) (i.castAdd 3) 1 () - b
            j i| < δ :=
  A.acquisition B hB A.horizon clock le_rfl j A.clockCut A.clockCut_gt 1 0
    A.restingInput A.restingInput A.restingInput_nonnegative A.restingInput_nonnegative
    (A.inputBox j) (A.inputBox_nonnegative j) (A.trainInput_le_box j)
    (A.restingInput_le_box j) (A.restingInput_le_box j)

end
end MindFormal.A617Choice.TrainingFamily.ProfilePlan
