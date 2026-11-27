import MindFormal.Example.A595Continuing.Arms
import MindFormal.Example.A595Continuing.World
import MindFormal.Run.ResidualBalance
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! F5's source-native singleton template. Its only stochastic inputs are
the original independent Brownian ground and its completion. Choose either
ST6 or ST13, positive noise size, an entering physical preparation and bit.
`program` constructs the future on EVERY current array/bit/pulse/release
tuple, with both native histories as outputs. `native_solution` certifies
all equations and gates; `record_at_cut` and `transition_at_cut` identify
the template with the original run after actual cuts using fresh original
innovations. The construction supplies no stationarity or continuity premise.
Settling estimates and escape projection are consumers of this one template.
-/
namespace MindFormal.A595Continuing
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

abbrev State := CurrentGroupState Unit (fun _ ↦ 1) (fun _ ↦ 2)
  (fun _ ↦ Unit) (fun _ ↦ Unit) (Unit → Bool)

abbrev Source := UnconfinedLearning.Coord ⊕ Empty → C(ℝ≥0, ℝ)

variable {Ω : Type*} [MeasurableSpace Ω]

def nativeWorld (arm : Arm) (ε : ℝ) (G : EquationGround Ω UnconfinedLearning.Coord)
    (bit : Bool) :=
  homogeneousWorld (fun _ : Unit ↦ mind arm ε)
    (fun _ ↦ by cases arm <;> rfl) G (fun _ ↦ bit)

def preparation (G : EquationGround Ω UnconfinedLearning.Coord)
    (s : PhysicalState 1 2 Unit Unit) : EquationStart G 1 2 Unit Unit :=
  ⟨fun _ ↦ s, measurable_const⟩

def family (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (s : PhysicalState 1 2 Unit Unit) (bit : Bool) :=
  (nativeWorld arm ε G bit).group (fun _ ↦ admission arm ε hε)
    (fun _ ↦ constantNoise arm ε) complete (fun _ ↦ preparation G s)

/-- Source law on continuous paths in the original finite Brownian basis. -/
def freshLaw (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G) :
    Measure Source :=
  (family arm ε hε G complete UnconfinedLearning.zeroStart false).freshLaw

instance freshLaw_probability (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G) :
    IsProbabilityMeasure (freshLaw arm ε hε G complete) :=
  AdmittedGroup.freshLaw_probability _

def program (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (H : ℝ≥0) : CurrentSegmentProgram Unit (H : ℝ) (fun _ ↦ 1) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) (Unit → Bool) Source :=
  (nativeWorld arm ε G false).program (fun _ ↦ admission arm ε hε)
    (fun _ ↦ constantNoise arm ε) complete
    (fun _ ↦ preparation G UnconfinedLearning.zeroStart) H

/-- Arrays, bit, unfinished pulse and both release durations are arbitrary.
The output paths and IV/V records satisfy the original coupled equations. -/
theorem native_solution (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : State) (w : Source) :
    let R := (program arm ε hε G complete H).residual (s,w)
    ResidualGroupSolution R R.path R.history :=
  residual_group_full_solution _

/-- Joint measurability is inherited from the constructed solver, not
assumed as a property of an unspecified Markov transition. -/
theorem transition_measurable (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (H : ℝ≥0) : Measurable (program arm ε hε G complete H).update :=
  CurrentSegmentProgram.update_measurable _

/-- Every entering current state uses the source-pushforward law of the
same native constructor. No empty-clock restriction occurs in this law. -/
theorem transition_law (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : State) :
    (program arm ε hε G complete H).kernel (freshLaw arm ε hε G complete) s =
      (freshLaw arm ε hε G complete).map
        (fun w ↦ (program arm ε hε G complete H).update (s,w)) := by
  have : IsProbabilityMeasure (freshLaw arm ε hε G complete) :=
    freshLaw_probability arm ε hε G complete
  exact (program arm ε hε G complete H).kernel_apply (freshLaw arm ε hε G complete) s

/-- Actual cuts preserve the current arrays, bit and both clock records.
The original finite preparation and bit are arbitrary; the segment map
itself takes their current, rather than their initial, values. -/
theorem record_at_cut (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (s : PhysicalState 1 2 Unit Unit) (bit : Bool) (τ : Ω → ℝ≥0) (H : ℝ≥0) :
    let W := nativeWorld arm ε G bit
    W.actualRecord (fun _ ↦ admission arm ε hε) (fun _ ↦ constantNoise arm ε)
      complete (fun _ ↦ preparation G s) τ H =ᵐ[G.μ]
    fun ω ↦ (program arm ε hε G complete H).record
      (W.currentState (fun _ ↦ admission arm ε hε) (fun _ ↦ constantNoise arm ε)
        complete (fun _ ↦ preparation G s) τ ω,
        BrownianFiltration.continuousFuture
          (Sum.elim G.brownian W.world.privateSource) τ ω) := by
  exact (nativeWorld arm ε G bit).record_actual (fun _ ↦ admission arm ε hε)
    (fun _ ↦ constantNoise arm ε) complete (fun _ ↦ preparation G s) τ H

/-- The constructed transition gives the conditional law at every finite
stopping cut of the original native run, with the original fresh innovations.
The holds on a test function concern its observation and integrability only. -/
theorem transition_at_cut (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (s : PhysicalState 1 2 Unit Unit) (bit : Bool) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0)
    (f : State → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f ((nativeWorld arm ε G bit).currentState
      (fun _ ↦ admission arm ε hε) (fun _ ↦ constantNoise arm ε) complete
      (fun _ ↦ preparation G s) (fun ω ↦ τ ω + H) ω)) G.μ) :
    let W := nativeWorld arm ε G bit
    G.μ[fun ω ↦ f (W.currentState (fun _ ↦ admission arm ε hε)
      (fun _ ↦ constantNoise arm ε) complete (fun _ ↦ preparation G s)
      (fun ω ↦ τ ω + H) ω) | hτ.measurableSpace] =ᵐ[G.μ]
    fun ω ↦ ∫ y, f y ∂(program arm ε hε G complete H).kernel
      (freshLaw arm ε hε G complete)
      (W.currentState (fun _ ↦ admission arm ε hε) (fun _ ↦ constantNoise arm ε)
        complete (fun _ ↦ preparation G s) τ ω) := by
  exact (nativeWorld arm ε G bit).restart_condExp (fun _ ↦ admission arm ε hε)
    (fun _ ↦ constantNoise arm ε) complete (fun _ ↦ preparation G s) hτ H f hf hi

end
end MindFormal.A595Continuing
