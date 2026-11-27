import MindFormal.Example.CompanionFoundations.WorldLaws
import MindFormal.Run.CompanionFoundations.PastCoin
import MindFormal.Tools.CompanionFoundations.ConditionalLaws
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set A771GlobalWellPosed
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Unit)

/-- A retained bit already known at the deterministic cut. The new source
is still the original Brownian increment source after that cut. -/
def worldBit (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ pastCoin G then 1 else 0

theorem worldBit_measurable :
    Measurable[(afterOne G).filtration 0] (worldBit G) :=
  Measurable.ite (pastCoin_measurable G) measurable_const measurable_const

/-- One causal world retains the bit through every native action history. -/
def conditionalWorld : ConstructedWorld cornerInstance (afterOne G) where
  world := fun _ _ ω _ ↦ worldBit G ω
  causal := {
    joint := Measurable.of_eval fun _ ↦
      ((worldBit_measurable G).mono ((afterOne G).filtration.le 0) le_rfl).comp measurable_snd
    history_progressive := by
      intro T
      have hb : Measurable[(afterOne G).filtration T] (worldBit G) :=
        (worldBit_measurable G).mono ((afterOne G).filtration.mono zero_le) le_rfl
      let : MeasurableSpace Ω := (afterOne G).filtration T
      exact Measurable.of_eval fun _ ↦ hb.comp measurable_snd
    common_bound := Filter.Eventually.of_forall fun ω _ _ _ _ ↦
      ⟨‖fun _ : Fin 1 ↦ worldBit G ω‖, norm_nonneg _, fun _ _ ↦ le_rfl⟩ }
  nonnegative := by
    intro ω _ _ _ _ _
    change 0 ≤ worldBit G ω
    unfold worldBit
    split_ifs <;> norm_num
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (Finset.mem_univ i))

variable (hG : CompletedEquationGround G)

def conditionalRun : ℝ≥0 → Ω → MindState (Fin 1) 1 Unit Unit :=
  globalRun (cornerStart (afterOne G)) corner_admission (afterOne_complete G hG)
    (conditionalWorld G)

theorem conditionalRun_native :
    IsOwnRun (cornerStart (afterOne G)) corner_admission (afterOne_complete G hG)
      (conditionalWorld G) (conditionalRun G hG) :=
  globalRun_isOwnRun (cornerStart (afterOne G)) corner_admission (afterOne_complete G hG)
    (conditionalWorld G)

theorem conditionalRun_initial :
    ∀ᵐ ω ∂G.μ, conditionalRun G hG 0 ω = cornerState :=
  ((conditionalRun_native G hG).solves 0 0).1

/-- The future receipt is evaluated on the actual native action record. -/
def conditionalFutureRead (ω : Ω) : ℝ :=
  strictPastInput (conditionalWorld G).world 1
    ((procRecords cornerInstance.reads cornerInstance.pause corner_admission.pause_positive
      (globalRun_continuous (cornerStart (afterOne G)) corner_admission
        (afterOne_complete G hG) (conditionalWorld G)) 1 ω false).val) ω 0

theorem conditionalFutureRead_eq : conditionalFutureRead G hG = worldBit G := rfl

/-- The two positive-mass histories within this one world have identical
physical starts and different conditional laws of a future native receipt. -/
theorem native_conditional_world_laws :
    G.μ (pastCoin G) ≠ 0 ∧ G.μ (pastCoin G)ᶜ ≠ 0 ∧
    conditionalReadLaw G.μ (pastCoin G) (conditionalFutureRead G hG) = Measure.dirac 1 ∧
    conditionalReadLaw G.μ (pastCoin G)ᶜ (conditionalFutureRead G hG) = Measure.dirac 0 ∧
    conditionalReadLaw G.μ (pastCoin G) (conditionalFutureRead G hG) ≠
      conditionalReadLaw G.μ (pastCoin G)ᶜ (conditionalFutureRead G hG) := by
  let := G.probability
  have hC : MeasurableSet (pastCoin G) :=
    (afterOne G).filtration.le 0 _ (pastCoin_measurable G)
  have hp := pastCoin_mass G
  have h₁ : conditionalReadLaw G.μ (pastCoin G) (conditionalFutureRead G hG) =
      Measure.dirac 1 := conditionalReadLaw_of_const hC hp.1 _ _ (by
        intro ω hω
        simp [conditionalFutureRead_eq, worldBit, hω])
  have h₀ : conditionalReadLaw G.μ (pastCoin G)ᶜ (conditionalFutureRead G hG) =
      Measure.dirac 0 := conditionalReadLaw_of_const hC.compl hp.2 _ _ (by
        intro ω hω
        simp only [mem_compl_iff] at hω
        simp [conditionalFutureRead_eq, worldBit, hω])
  refine ⟨hp.1, hp.2, h₁, h₀, ?_⟩
  rw [h₁, h₀]
  exact dirac_ne_dirac (by norm_num)

end
end MindFormal.CompanionFoundations
