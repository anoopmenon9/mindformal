import MindFormal.Example.A595Continuing.Groups
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! Actual IV/V cuts for F5. A native slot is censored at a finite deadline:
if it is absent, the deadline remains the cut, rather than an invented hit.
The stopping-time property is proved from the constructed admitted family.
Thus the residual restart contract applies to actual native records with
no supplied event-validity or fresh-innovation premise.
-/
namespace MindFormal.A595Continuing
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def encounter (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (s : PhysicalState 1 2 Unit Unit) (bit c : Bool) (j : ℕ) (D : ℝ≥0) : Ω → ℝ≥0 :=
  (family arm ε hε G complete s bit).encounterTime ((),c) j D

theorem encounter_stopping (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (s : PhysicalState 1 2 Unit Unit) (bit c : Bool) (j : ℕ) (D : ℝ≥0) :
    IsStoppingTime G.filtration
      (fun ω ↦ (encounter arm ε hε G complete s bit c j D ω : WithTop ℝ≥0)) :=
  admittedGroup_encounterTime_stopping _ _ _ _

/-- The full conditional transition at an actual native IV/V slot (or
its finite censoring deadline), including the closed cut's bit and clocks. -/
theorem transition_at_encounter (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω UnconfinedLearning.Coord) (complete : CompletedEquationGround G)
    (s : PhysicalState 1 2 Unit Unit) (bit c : Bool) (j : ℕ) (D H : ℝ≥0)
    (f : State → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f ((nativeWorld arm ε G bit).currentState
      (fun _ ↦ admission arm ε hε) (fun _ ↦ constantNoise arm ε) complete
      (fun _ ↦ preparation G s)
      (fun ω ↦ encounter arm ε hε G complete s bit c j D ω + H) ω)) G.μ) :
    let τ := encounter arm ε hε G complete s bit c j D
    let W := nativeWorld arm ε G bit
    G.μ[fun ω ↦ f (W.currentState (fun _ ↦ admission arm ε hε)
      (fun _ ↦ constantNoise arm ε) complete (fun _ ↦ preparation G s)
      (fun ω ↦ τ ω + H) ω) |
        (encounter_stopping arm ε hε G complete s bit c j D).measurableSpace] =ᵐ[G.μ]
    fun ω ↦ ∫ y, f y ∂(program arm ε hε G complete H).kernel
      (freshLaw arm ε hε G complete)
      (W.currentState (fun _ ↦ admission arm ε hε) (fun _ ↦ constantNoise arm ε)
        complete (fun _ ↦ preparation G s) τ ω) :=
  transition_at_cut arm ε hε G complete s bit
    (encounter_stopping arm ε hε G complete s bit c j D) H f hf hi

variable {A : Type} [Fintype A] [Nonempty A]

/-- The same proved stopping contract for every sender and both clocks
in any finite act-responsive group, ready for `group_transition_at_cut`. -/
theorem group_encounter_stopping (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → PhysicalState 1 2 Unit Unit) (bits : A → Bool) (c : A × Bool) (j : ℕ) (D : ℝ≥0) :
    IsStoppingTime G.filtration (fun ω ↦
      ((groupFamily arm ε hε G complete s bits).encounterTime c j D ω : WithTop ℝ≥0)) :=
  admittedGroup_encounterTime_stopping _ _ _ _

end
end MindFormal.A595Continuing
