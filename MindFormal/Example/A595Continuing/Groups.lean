import MindFormal.Example.A595Continuing.Native
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

/-! The finite-population instantiation of F5. Each member gets its own
copy of the original finite Brownian coordinates, with positive constant
loading on activity, relation and both values and zero loading on D4.
The ST7 world couples their actual V records through the bounded received
stream. This module constructs the admitted family and its full residual
transition; invariant probabilities and long-time estimates are consumers.
-/
namespace MindFormal.A595Continuing
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]

/-- Disjoint source blocks preserve every non-noise field of the chosen arm. -/
def groupMind (arm : Arm) (ε : ℝ) (a : A) :
    EquationInstance 1 2 Unit Unit (A × UnconfinedLearning.Coord) :=
  { mind arm ε with
    amplitude := fun z c j ↦ if j.1 = a then (mind arm ε).amplitude z c j.2 else 0 }

omit [Nonempty A] in
theorem group_admission (arm : Arm) (ε : ℝ) (hε : 0 < ε) (a : A) :
    InstanceAdmission (groupMind arm ε a) := by
  have hc : (groupMind arm ε a).amplitude =
      fun _ ↦ (groupMind arm ε a).amplitude (0,0,0) := by cases arm <;> rfl
  refine { admission arm ε hε with
    amplitude_lipschitz := ?_
    amplitude_growth := ?_
    activity_amplitude_bounded := ?_
    activity_noise_present := ?_
    relation_noise_present := ?_
    value_noise_present := ?_
    trace_noise_zero := ?_ }
  · rw [hc]
    exact fun _ _ ↦ ⟨0, (LipschitzWith.const _).lipschitzOnWith⟩
  · rw [hc]
    exact primitiveGrowth_of_lipschitz (LipschitzWith.const _) _
  · refine ⟨ε, fun z _ i ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro j
    cases arm <;> simp only [groupMind, mind, UnconfinedLearning.mind]
    all_goals split_ifs <;> simp [abs_of_pos hε, hε.le]
  · intro z _ i h
    have he := congrFun h (a, .inr (.inl i))
    cases arm <;> simp [groupMind, mind, UnconfinedLearning.mind, hε.ne'] at he
  · intro z _ i j h
    have he := congrFun h (a, .inl (i,j))
    cases arm <;> simp [groupMind, mind, UnconfinedLearning.mind, hε.ne'] at he
  · intro z _ i t h
    have he := congrFun (congrFun h 0) (a, .inr (.inr (.inl (i,0,t))))
    cases arm <;> simp [groupMind, mind, UnconfinedLearning.mind, hε.ne'] at he
  · intro z i l j
    cases arm <;> simp [groupMind, mind, UnconfinedLearning.mind]

def groupConstantNoise (arm : Arm) (ε : ℝ) (a : A) :
    ConstantInstanceNoise (groupMind arm ε a) where
  matrix := (groupMind arm ε a).amplitude (0,0,0)
  constant := by intro z; cases arm <;> rfl

abbrev GroupState (A : Type) := CurrentGroupState A (fun _ ↦ 1) (fun _ ↦ 2)
  (fun _ ↦ Unit) (fun _ ↦ Unit) (A → Bool)

abbrev GroupSource (A : Type) := (A × UnconfinedLearning.Coord) ⊕ Empty → C(ℝ≥0, ℝ)

variable {Ω : Type*} [MeasurableSpace Ω]

def groupWorld (arm : Arm) (ε : ℝ)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (bits : A → Bool) :=
  homogeneousWorld (groupMind arm ε) (fun _ ↦ by cases arm <;> rfl) G bits

def groupPreparation (G : EquationGround Ω (A × UnconfinedLearning.Coord))
    (s : A → PhysicalState 1 2 Unit Unit) (a : A) : EquationStart G 1 2 Unit Unit :=
  ⟨fun _ ↦ s a, measurable_const⟩

def groupFamily (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → PhysicalState 1 2 Unit Unit) (bits : A → Bool) :=
  (groupWorld arm ε G bits).group (group_admission arm ε hε)
    (groupConstantNoise arm ε) complete (groupPreparation G s)

def groupProgram (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) : CurrentSegmentProgram A (H : ℝ) (fun _ ↦ 1) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) (A → Bool) (GroupSource A) :=
  (groupWorld arm ε G (fun _ ↦ false)).program (group_admission arm ε hε)
    (groupConstantNoise arm ε) complete
    (groupPreparation G (fun _ ↦ UnconfinedLearning.zeroStart)) H

def groupFreshLaw (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    Measure (GroupSource A) :=
  (groupFamily arm ε hε G complete (fun _ ↦ UnconfinedLearning.zeroStart) (fun _ ↦ false)).freshLaw

instance groupFreshLaw_probability (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G) :
    IsProbabilityMeasure (groupFreshLaw arm ε hε G complete) :=
  AdmittedGroup.freshLaw_probability _

/-- Every member's two native histories and reflected physical equations
are constructed together for every entering full group state. -/
theorem group_native_solution (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : GroupState A) (w : GroupSource A) :
    let R := (groupProgram arm ε hε G complete H).residual (s,w)
    ResidualGroupSolution R R.path R.history :=
  residual_group_full_solution _

theorem group_transition_measurable (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) : Measurable (groupProgram arm ε hε G complete H).update :=
  CurrentSegmentProgram.update_measurable _

theorem group_transition_law (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H : ℝ≥0) (s : GroupState A) :
    (groupProgram arm ε hε G complete H).kernel (groupFreshLaw arm ε hε G complete) s =
      (groupFreshLaw arm ε hε G complete).map
        (fun w ↦ (groupProgram arm ε hε G complete H).update (s,w)) :=
  CurrentSegmentProgram.kernel_apply _ _ _

/-- The original finite group uses this very transition after stopping cuts.
No independent replacement run is substituted for its continuation. -/
theorem group_transition_at_cut (arm : Arm) (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A → PhysicalState 1 2 Unit Unit) (bits : A → Bool) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0))) (H : ℝ≥0)
    (f : GroupState A → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f ((groupWorld arm ε G bits).currentState
      (group_admission arm ε hε) (groupConstantNoise arm ε) complete
      (groupPreparation G s) (fun ω ↦ τ ω + H) ω)) G.μ) :
    let W := groupWorld arm ε G bits
    G.μ[fun ω ↦ f (W.currentState (group_admission arm ε hε)
      (groupConstantNoise arm ε) complete (groupPreparation G s)
      (fun ω ↦ τ ω + H) ω) | hτ.measurableSpace] =ᵐ[G.μ]
    fun ω ↦ ∫ y, f y ∂(groupProgram arm ε hε G complete H).kernel
      (groupFreshLaw arm ε hε G complete)
      (W.currentState (group_admission arm ε hε) (groupConstantNoise arm ε)
        complete (groupPreparation G s) τ ω) := by
  exact (groupWorld arm ε G bits).restart_condExp (group_admission arm ε hε)
    (groupConstantNoise arm ε) complete (groupPreparation G s) hτ H f hf hi

end
end MindFormal.A595Continuing
