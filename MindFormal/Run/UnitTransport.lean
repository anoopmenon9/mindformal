import MindFormal.Equations.UnitTransport
import MindFormal.Run.DiagonalOwn
set_option linter.style.header false

/-!
The primitive changes of units at the run layer: the same ground and world,
the image start, native observations and full extended amplitude.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace UnitTransport
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The physical retraction commutes with RP1.4 on every real state. -/
theorem physicalRetract_state (a : ℝ) (s : MindState (Fin N) n T Λ) :
    (physicalRetract (state a s)).val = state a (physicalRetract s).val := by
  funext c
  rcases c with ij | (i | (iba | il)) <;> simp [physicalRetract, state, factor]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The transported read argument is the original activity and value bank. -/
theorem readArgument_physical (a : ℝ) (ha : 0 < a) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    readArgument a (physicalReadState i (physicalRetract (state a s))) =
      physicalReadState i (physicalRetract s) := by
  apply Subtype.ext
  ext b t <;> simp [readArgument, physicalReadState, physicalRetract, state, factor,
    mindActivity, mindValue, Pi.smul_apply, smul_eq_mul, ha.ne']

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The actual native guards retain their values under RP1.4 on every real state. -/
theorem guards (I : EquationInstance N n T Λ J) (a : ℝ) (ha : 0 < a)
    (c : Bool) (s : MindState (Fin N) n T Λ) :
    (rescale I a ha).reads.guards c (physicalRetract (state a s)) =
      I.reads.guards c (physicalRetract s) := by
  funext i
  cases c <;> simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, rescale,
    Bool.false_eq_true, ite_false, ite_true, ContinuousMap.comp_apply,
    readArgument_physical a ha]
  simp [mindActivity, physicalRetract, state, factor]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Both native scores retain their values and therefore their full priority order. -/
theorem scores (I : EquationInstance N n T Λ J) (a : ℝ) (ha : 0 < a)
    (c : Bool) (s : MindState (Fin N) n T Λ) :
    (rescale I a ha).reads.scores c (physicalRetract (state a s)) =
      I.reads.scores c (physicalRetract s) := by
  funext i
  cases c <;> simp only [PhysicalNativeReads.scores, ContinuousMap.coe_mk, rescale,
    Bool.false_eq_true, ite_false, ite_true, ContinuousMap.comp_apply,
    readArgument_physical a ha]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- RP1.4 carries the full extended amplitude at every real argument,
including the physical retraction and all focus interpolation branches. -/
theorem extendedAmplitude (I : EquationInstance N n T Λ J) (a : ℝ) (ha : 0 < a)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) :
    (rescale I a ha).extendedAmplitude (u, q, state a s) =
      diagonalRows (factor a) (I.extendedAmplitude (u, q, s)) := by
  have hs : (physicalRetract (state a s)).val = state a (physicalRetract s).val :=
    physicalRetract_state a s
  funext c j
  simp only [EquationInstance.extendedAmplitude, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, diagonalRows_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp only [rescale, instanceArgs, hs, state_inv ha.ne']
  ring

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The positive instance scale has a nonzero factor in every state coordinate. -/
theorem factor_ne_zero (a : ℝ) (ha : 0 < a) (c : CoordinateIndex (Fin N) n T Λ) :
    factor a c ≠ 0 := by
  rcases c with ij | (i | (iba | il)) <;> simp [factor, ha.ne']


omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The primitive full amplitude is the exact inverse-argument diagonal
transport used by the common own-run comparison. -/
theorem primitive_amplitude (I : EquationInstance N n T Λ J) (a : ℝ) (ha : 0 < a)
    (z : InstanceArguments N n T Λ) :
    (rescale I a ha).amplitude z = diagonalRows (factor a)
      (I.amplitude (diagonalMap (fun c ↦ (factor a c)⁻¹) z.1, z.2)) := by
  have he : diagonalMap (fun c ↦ (factor a c)⁻¹) z.1 = state a⁻¹ z.1 := by
    funext c
    rcases c with ij | (i | (iba | il)) <;> simp [diagonalMap_apply, state, factor]
  rw [he]
  rfl

/-- RP1.4 on the original experiment, retaining its ground and world and
mapping its start. Admission and finite row bounds are derived. -/
def experiment (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    StateExperiment Ω N n T Λ J :=
  DiagonalOwn.experiment E (rescale E.mind a ha) (admitted E.admission a ha)
    (factor a) (factor_ne_zero a ha) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind a ha)

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Both native threshold tests agree through the physical state map. -/
theorem guard_test (I : EquationInstance N n T Λ J) (a : ℝ) (ha : 0 < a)
    (c : Bool) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    0 ≤ I.reads.guards c (physicalRetract s) i ↔
      0 ≤ (rescale I a ha).reads.guards c (physicalRetract (state a s)) i := by
  rw [guards]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Native score comparisons, including ties, agree under the state map. -/
theorem score_order (I : EquationInstance N n T Λ J) (a : ℝ) (ha : 0 < a)
    (c : Bool) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    I.reads.scores c (physicalRetract s) i ≤ I.reads.scores c (physicalRetract s) j ↔
      (rescale I a ha).reads.scores c (physicalRetract (state a s)) i ≤
        (rescale I a ha).reads.scores c (physicalRetract (state a s)) j := by
  rw [scores]

/-- At each pair of actual construction levels the state maps agree until
the first exit of the original state from either clamp box. No agreement of
the two independently constructed stage histories is assumed. -/
theorem level_state_map (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∀ᵐ ω ∂E.ground.μ,
      (∀ j, StateMindData.StagesAgree (E.bridge.level k) ((experiment E a ha).bridge.level k)
        j ω (StateMindData.imageExit (E.bridge.level k) ((experiment E a ha).bridge.level k)
          (factor a) ω)) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤
          StateMindData.imageExit (E.bridge.level k) ((experiment E a ha).bridge.level k)
            (factor a) ω →
        ((experiment E a ha).bridge.level k).finalStage.state t ω =
          state a ((E.bridge.level k).finalStage.state t ω) :=
  DiagonalOwn.level_state_map E (rescale E.mind a ha) (admitted E.admission a ha)
    (factor a) (factor_ne_zero a ha) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind a ha) rfl (guard_test E.mind a ha)
    (score_order E.mind a ha) (drift E.admission a ha) k

/-- The two independently constructed own states are images almost surely,
throughout the horizon. Both level families are allowed their different
state clamp boxes; continuity and nonexplosion remove both clamps. -/
theorem own_state (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      (((experiment E a ha).supportHistory ω).path t).val =
        state a (((E.supportHistory ω).path t).val) :=
  DiagonalOwn.own_state E (rescale E.mind a ha) (admitted E.admission a ha)
    (factor a) (factor_ne_zero a ha) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind a ha) rfl (guard_test E.mind a ha)
    (score_order E.mind a ha) (drift E.admission a ha)

/-- Every native slot of both clocks agrees on every prefix horizon,
including all absence markers. These are the own runs' measured records. -/
theorem own_records (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂E.ground.μ, ∀ H : ℝ≥0, H ≤ E.horizon → ∀ c k,
      (experiment E a ha).supportRecord H c k ω = E.supportRecord H c k ω :=
  DiagonalOwn.own_records E (rescale E.mind a ha) (admitted E.admission a ha)
    (factor a) (factor_ne_zero a ha) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind a ha) rfl (guard_test E.mind a ha)
    (score_order E.mind a ha) (drift E.admission a ha)

/-- The equal own records return the same strictly causal world input and
produce the same half-open native focus pulse at every horizon time. -/
theorem own_input_focus (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      ((experiment E a ha).supportHistory ω).input t = (E.supportHistory ω).input t ∧
      ((experiment E a ha).supportHistory ω).pulse t = (E.supportHistory ω).pulse t :=
  DiagonalOwn.own_input_focus E (rescale E.mind a ha) (admitted E.admission a ha)
    (factor a) (factor_ne_zero a ha) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind a ha) rfl (guard_test E.mind a ha)
    (score_order E.mind a ha) (drift E.admission a ha)

/-- The entire own loading, with every Brownian source and cross-loading,
is carried by the same state map at every time through the horizon. -/
theorem own_loading (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      (experiment E a ha).ownLoading ω t = diagonalRows (factor a) (E.ownLoading ω t) :=
  DiagonalOwn.own_loading E (rescale E.mind a ha) (admitted E.admission a ha)
    (factor a) (factor_ne_zero a ha) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind a ha) rfl (guard_test E.mind a ha)
    (score_order E.mind a ha) (drift E.admission a ha)

/-- The independently constructed own drivers obey the state map on one
event at every time. The proof uses surviving levels and the actual full
loading rows; relation and value rows need no global amplitude bound. -/
theorem own_driver (E : StateExperiment Ω N n T Λ J) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0,
      (experiment E a ha).ownPath t ω = state a (E.ownPath t ω) :=
  DiagonalOwn.own_driver E (rescale E.mind a ha) (admitted E.admission a ha)
    (factor a) (factor_ne_zero a ha) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind a ha) rfl (guard_test E.mind a ha)
    (score_order E.mind a ha) (drift E.admission a ha)

omit [MeasurableSpace Ω] in
/-- The unit map preserves both complete timed native histories on every
continuous path, before any stochastic or own-run restriction. -/
theorem path_records (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (a : ℝ) (ha : 0 < a)
    {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (ω : Ω) :
    procRecords (rescale I a ha).reads I.pause A.pause_positive
      (fun ω ↦ (stateLinear a).continuous.comp (hX ω)) H ω =
      procRecords I.reads I.pause A.pause_positive hX H ω :=
  procRecords_map I.reads I.pause A.pause_positive (rescale I a ha).reads
    ⟨stateLinear a, (stateLinear a).continuous⟩
    (guard_test I a ha) (score_order I a ha) hX H ω

end UnitTransport
end
end MindFormal
