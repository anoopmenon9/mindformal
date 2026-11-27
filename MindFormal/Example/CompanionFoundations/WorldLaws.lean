import MindFormal.Example.CompanionFoundations.Corners
import MindFormal.Run.A771GlobalWellPosed.Contract
set_option linter.style.header false

namespace MindFormal.CompanionFoundations
noncomputable section
open MeasureTheory ProbabilityTheory Set A771GlobalWellPosed
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Unit)

/-- The retained world bit selects a constant nonnegative sensed input. It
is a causal world for every later native action history, not a clamped path. -/
def constantWorld (r : ℝ) (hr : 0 ≤ r) : ConstructedWorld cornerInstance G where
  world := fun _ _ _ _ ↦ r
  causal := {
    joint := measurable_const
    history_progressive := fun _ ↦ measurable_const
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨‖fun _ : Fin 1 ↦ r‖, norm_nonneg _, fun _ _ ↦ le_rfl⟩ }
  nonnegative := fun _ _ _ _ _ _ ↦ hr
  off_sensed := by
    intro _ _ _ _ _ i hi
    exact False.elim (hi (Finset.mem_univ i))

def cornerStart : EquationStart G 1 1 Unit Unit where
  state := fun _ ↦ ⟨cornerState, corner_physical⟩
  measurable := measurable_const

variable (hG : CompletedEquationGround G)

def worldRun (r : ℝ) (hr : 0 ≤ r) : ℝ≥0 → Ω → MindState (Fin 1) 1 Unit Unit :=
  globalRun (cornerStart G) corner_admission hG (constantWorld G r hr)

theorem worldRun_native (r : ℝ) (hr : 0 ≤ r) :
    IsOwnRun (cornerStart G) corner_admission hG (constantWorld G r hr) (worldRun G hG r hr) :=
  globalRun_isOwnRun (cornerStart G) corner_admission hG (constantWorld G r hr)

theorem worldRun_initial (r : ℝ) (hr : 0 ≤ r) :
    ∀ᵐ ω ∂G.μ, worldRun G hG r hr 0 ω = cornerState :=
  ((worldRun_native G hG r hr).solves 0 0).1

/-- A future native receipt read, from the world's strict-past response to
the actual action record. All state coordinates, both event clocks, loading,
and the activity floor in `worldRun` remain live. -/
def futureInputRead (r : ℝ) (hr : 0 ≤ r) (ω : Ω) : ℝ :=
  strictPastInput (constantWorld G r hr).world 1
    ((procRecords cornerInstance.reads cornerInstance.pause corner_admission.pause_positive
      (globalRun_continuous (cornerStart G) corner_admission hG (constantWorld G r hr)) 1 ω
        false).val) ω 0

theorem futureInputRead_eq (r : ℝ) (hr : 0 ≤ r) :
    futureInputRead G hG r hr = fun _ ↦ r := rfl

/-- Actual admitted native continuations from the identical full physical
start can have different future record laws when a retained world bit differs.
The read is the receipt at time one; the laws are Dirac 0 and Dirac 1. -/
theorem native_world_laws_differ :
    (∀ᵐ ω ∂G.μ, worldRun G hG 0 le_rfl 0 ω = worldRun G hG 1 zero_le_one 0 ω) ∧
    G.μ.map (futureInputRead G hG 0 le_rfl) ≠
      G.μ.map (futureInputRead G hG 1 zero_le_one) := by
  let := G.probability
  constructor
  · filter_upwards [worldRun_initial G hG 0 le_rfl, worldRun_initial G hG 1 zero_le_one]
      with ω h0 h1
    exact h0.trans h1.symm
  · simp only [futureInputRead_eq, Measure.map_const, measure_univ, one_smul]
    exact dirac_ne_dirac (by norm_num)

end
end MindFormal.CompanionFoundations
