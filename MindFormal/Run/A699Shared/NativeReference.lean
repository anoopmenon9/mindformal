import MindFormal.Run.ResidualGroupUniqueness
import MindFormal.Run.ReferenceConvolution
import MindFormal.Tools.A699Shared.Quadrature
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology Nat

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ≥0}
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]

/-- The complete deterministic reference keeps the primitive world,
full writers, current physical arrays, unfinished pulses and both releases.
Only the reference innovation is zero, as prescribed in H3. -/
def referenceData (D : ResidualGroupData A (H : ℝ) N n V Λ) :
    ResidualGroupData A (H : ℝ) N n V Λ :=
  { D with
    equations := { D.equations with
      member := fun a ↦ { D.equations.member a with
        driver := 0
        driver_zero := rfl
        driver_trace := fun _ _ _ ↦ rfl } } }

/-- Native reference obtained from primitive data by the existing causal
finite-clock construction. Its input and mode are evaluated on its own
constructed history. No presence schedule, solution, or successful native
event is a field of the input. -/
def nativeReference (D : ResidualGroupData A (H : ℝ) N n V Λ) (a : A) :
    LearningReference (D.equations.member a).data H where
  start := (D.equations.member a).start
  input := (referenceData D).input (referenceData D).history a
  mode := (referenceData D).pulse (referenceData D).history a
  input_measurable :=
    ((referenceData D).equations.single (referenceData D).history a).world.measurable
      _ ((referenceData D).history (a, false)).property
  mode_measurable := residual_group_pulse_measurable _ _ _
  input_nonnegative := by
    intro t ht
    simpa only [PhysicalWorld.input, max_eq_left ht.1] using
      ((referenceData D).equations.single (referenceData D).history a).world.nonnegative
        _ ((referenceData D).history (a, false)).property t ht
  mode_binary := fun t _ i ↦ residualPulse_binary _ _ _ t i
  path := (referenceData D).memberResponse (referenceData D).history a
  physical := (residual_group_response_spec (referenceData D) (referenceData D).history a).2.1
  integrable :=
    (residual_group_response_spec (referenceData D) (referenceData D).history a).2.2.choose
  equation :=
    (residual_group_response_spec (referenceData D) (referenceData D).history a).2.2.choose_spec

/-- Construction and uniqueness of the complete native reference, with
all floor, writer and event equations and both unequal inherited clocks.
Consumers supply the original physical drift/read primitives and the
specified realized causal world. The conclusion concerns the reference;
it does not assert that an actual noisy trajectory has zero innovation. -/
theorem native_reference_solution (D : ResidualGroupData A (H : ℝ) N n V Λ) :
    ResidualGroupSolution (referenceData D) (referenceData D).path (referenceData D).history ∧
    (∀ x h, ResidualGroupSolution (referenceData D) x h →
      h = (referenceData D).history ∧ x = (referenceData D).path) ∧
    (∀ a, (nativeReference D a).path = (nativeReference D a).free) ∧
    ∀ c, Set.Finite
      {j | (((referenceData D).observe (referenceData D).path c).search j).event ≠ none} ∧
      Set.ncard
        {j | (((referenceData D).observe (referenceData D).path c).search j).event ≠ none} ≤
        1 + ⌊(H : ℝ) / (D.equations.member c.1).pause c.2⌋₊ := by
  exact ⟨residual_group_full_solution _, residual_group_unique _,
    fun a ↦ learningReference_floor_inactive (nativeReference D a),
    fun c ↦ native_schedule_finite_count ((referenceData D).observe (referenceData D).path c)⟩

theorem native_reference_integral (D : ResidualGroupData A (H : ℝ) N n V Λ)
    (a : A) (t : HorizonTime H) :
    (nativeReference D a).path t = (D.equations.member a).start.val +
      ∫ s in (0 : ℝ)..(t : ℝ), assembledDrift (D.equations.member a).data
        ((nativeReference D a).input s) ((nativeReference D a).mode s)
        ((nativeReference D a).path.IccExtend H.coe_nonneg s) := by
  have he := congrArg (fun f : C(HorizonTime H, MindState (Fin (N a)) (n a) (V a) (Λ a)) ↦ f t)
    (learningReference_floor_inactive (nativeReference D a))
  change (nativeReference D a).path t = (D.equations.member a).start.val +
    (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift (D.equations.member a).data
      ((nativeReference D a).input s) ((nativeReference D a).mode s)
      ((nativeReference D a).path.IccExtend H.coe_nonneg s)) + 0 at he
  simpa only [add_zero] using he

end
end MindFormal.A699Shared
