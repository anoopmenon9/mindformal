import MindFormal.Equations.ValueUnits
import MindFormal.Run.DiagonalOwn
set_option linter.style.header false

/-! RP1.5 on every admitted mind's own noisy run. Every value kind has its
own positive factor, shared across contents and horizons; every joint source
loading and both timed native clocks are retained. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace ValueUnits
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The read argument cancels the value-kind units on every real state. -/
theorem readArgument_physical (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    (s : MindState (Fin N) n T Λ) (i : Fin N) :
    readArgument (fun b ↦ (h b)⁻¹) (physicalReadState i (physicalRetract (state h s))) =
      physicalReadState i (physicalRetract s) := by
  apply Subtype.ext
  ext b t <;> simp [readArgument, physicalReadState, physicalRetract, state, factor,
    mindActivity, mindValue, values, fun b ↦ (hh b).ne']

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Both native guards have their original values on the image state. -/
theorem guards (I : EquationInstance N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    (c : Bool) (s : MindState (Fin N) n T Λ) :
    (rescale I h).reads.guards c (physicalRetract (state h s)) =
      I.reads.guards c (physicalRetract s) := by
  funext i
  cases c <;> simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, rescale,
    Bool.false_eq_true, ite_false, ite_true, ContinuousMap.comp_apply,
    readArgument_physical h hh]
  simp [mindActivity, physicalRetract, state, factor]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Both native scores retain their values and their full priority order. -/
theorem scores (I : EquationInstance N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    (c : Bool) (s : MindState (Fin N) n T Λ) :
    (rescale I h).reads.scores c (physicalRetract (state h s)) =
      I.reads.scores c (physicalRetract s) := by
  funext i
  cases c <;> simp only [PhysicalNativeReads.scores, ContinuousMap.coe_mk, rescale,
    Bool.false_eq_true, ite_false, ite_true, ContinuousMap.comp_apply,
    readArgument_physical h hh]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Every state factor is nonzero for positive value-kind units. -/
theorem factor_ne_zero (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    (c : CoordinateIndex (Fin N) n T Λ) : factor h c ≠ 0 := by
  rcases c with ij | (i | (iba | il)) <;> simp [factor, fun b ↦ (hh b).ne']

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- The full primitive amplitude uses the reciprocal argument diagonal. -/
theorem primitive_amplitude (I : EquationInstance N n T Λ J) (h : Fin n → ℝ)
    (z : InstanceArguments N n T Λ) :
    (rescale I h).amplitude z = diagonalRows (factor h)
      (I.amplitude (diagonalMap (fun c ↦ (factor h c)⁻¹) z.1, z.2)) := by
  have he : diagonalMap (fun c ↦ (factor h c)⁻¹) z.1 = state (fun b ↦ (h b)⁻¹) z.1 := by
    funext c
    rcases c with ij | (i | (iba | il)) <;> simp [diagonalMap_apply, state, factor]
  rw [he]
  rfl

/-- RP1.5 on the original experiment, retaining its ground and world and
mapping its start. Admission and finite row bounds are derived. -/
def experiment (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) :
    StateExperiment Ω N n T Λ J :=
  DiagonalOwn.experiment E (rescale E.mind h) (admitted E.admission h hh)
    (factor h) (factor_ne_zero h hh) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind h)

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Both native threshold tests agree through the physical state map. -/
theorem guard_test (I : EquationInstance N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    (c : Bool) (s : MindState (Fin N) n T Λ) (i : Fin N) :
    0 ≤ I.reads.guards c (physicalRetract s) i ↔
      0 ≤ (rescale I h).reads.guards c (physicalRetract (state h s)) i := by
  rw [guards I h hh]

omit [Fintype T] [Fintype Λ] [Fintype J] in
/-- Native score comparisons, including ties, agree under the state map. -/
theorem score_order (I : EquationInstance N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    (c : Bool) (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    I.reads.scores c (physicalRetract s) i ≤ I.reads.scores c (physicalRetract s) j ↔
      (rescale I h).reads.scores c (physicalRetract (state h s)) i ≤
        (rescale I h).reads.scores c (physicalRetract (state h s)) j := by
  rw [scores I h hh]

/-- At each pair of actual construction levels the state maps agree until
the first exit of the original state from either clamp box. No agreement of
the two independently constructed stage histories is assumed. -/
theorem level_state_map (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ)
    (hh : ∀ b, 0 < h b) (k : ℕ) :
    ∀ᵐ ω ∂E.ground.μ,
      (∀ j, StateMindData.StagesAgree (E.bridge.level k) ((experiment E h hh).bridge.level k)
        j ω (StateMindData.imageExit (E.bridge.level k) ((experiment E h hh).bridge.level k)
          (factor h) ω)) ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤
          StateMindData.imageExit (E.bridge.level k) ((experiment E h hh).bridge.level k)
            (factor h) ω →
        ((experiment E h hh).bridge.level k).finalStage.state t ω =
          state h ((E.bridge.level k).finalStage.state t ω) :=
  DiagonalOwn.level_state_map E (rescale E.mind h) (admitted E.admission h hh)
    (factor h) (factor_ne_zero h hh) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind h) rfl (guard_test E.mind h hh)
    (score_order E.mind h hh) (drift E.mind h hh) k

/-- The two independently constructed own states are images almost surely,
throughout the horizon. Both level families are allowed their different
state clamp boxes; continuity and nonexplosion remove both clamps. -/
theorem own_state (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      (((experiment E h hh).supportHistory ω).path t).val =
        state h (((E.supportHistory ω).path t).val) :=
  DiagonalOwn.own_state E (rescale E.mind h) (admitted E.admission h hh)
    (factor h) (factor_ne_zero h hh) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind h) rfl (guard_test E.mind h hh)
    (score_order E.mind h hh) (drift E.mind h hh)

/-- Every native slot of both clocks agrees on every prefix horizon,
including all absence markers. These are the own runs' measured records. -/
theorem own_records (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) :
    ∀ᵐ ω ∂E.ground.μ, ∀ H : ℝ≥0, H ≤ E.horizon → ∀ c k,
      (experiment E h hh).supportRecord H c k ω = E.supportRecord H c k ω :=
  DiagonalOwn.own_records E (rescale E.mind h) (admitted E.admission h hh)
    (factor h) (factor_ne_zero h hh) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind h) rfl (guard_test E.mind h hh)
    (score_order E.mind h hh) (drift E.mind h hh)

/-- The equal own records return the same strictly causal world input and
produce the same half-open native focus pulse at every horizon time. -/
theorem own_input_focus (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      ((experiment E h hh).supportHistory ω).input t = (E.supportHistory ω).input t ∧
      ((experiment E h hh).supportHistory ω).pulse t = (E.supportHistory ω).pulse t :=
  DiagonalOwn.own_input_focus E (rescale E.mind h) (admitted E.admission h hh)
    (factor h) (factor_ne_zero h hh) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind h) rfl (guard_test E.mind h hh)
    (score_order E.mind h hh) (drift E.mind h hh)

/-- The entire own loading, with every Brownian source and cross-loading,
is carried by the same state map at every time through the horizon. -/
theorem own_loading (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0, t ≤ E.horizon →
      (experiment E h hh).ownLoading ω t = diagonalRows (factor h) (E.ownLoading ω t) :=
  DiagonalOwn.own_loading E (rescale E.mind h) (admitted E.admission h hh)
    (factor h) (factor_ne_zero h hh) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind h) rfl (guard_test E.mind h hh)
    (score_order E.mind h hh) (drift E.mind h hh)

/-- The independently constructed own drivers obey the state map on one
event at every time. The proof uses surviving levels and the actual full
loading rows; relation and value rows need no global amplitude bound. -/
theorem own_driver (E : StateExperiment Ω N n T Λ J) (h : Fin n → ℝ) (hh : ∀ b, 0 < h b) :
    ∀ᵐ ω ∂E.ground.μ, ∀ t : ℝ≥0,
      (experiment E h hh).ownPath t ω = state h (E.ownPath t ω) :=
  DiagonalOwn.own_driver E (rescale E.mind h) (admitted E.admission h hh)
    (factor h) (factor_ne_zero h hh) (fun _ ↦ rfl) (fun _ _ ↦ rfl) rfl
    (primitive_amplitude E.mind h) rfl (guard_test E.mind h hh)
    (score_order E.mind h hh) (drift E.mind h hh)

omit [MeasurableSpace Ω] in
/-- The unit map preserves both complete timed native histories on every
continuous path, before any stochastic or own-run restriction. -/
theorem path_records (I : EquationInstance N n T Λ J) (A : InstanceAdmission I)
    (h : Fin n → ℝ) (hh : ∀ b, 0 < h b)
    {X : ℝ≥0 → Ω → MindState (Fin N) n T Λ} (hX : ∀ ω, Continuous fun t ↦ X t ω)
    (H : ℝ≥0) (ω : Ω) :
    procRecords (rescale I h).reads I.pause A.pause_positive
      (fun ω ↦ (stateLinear h).continuous.comp (hX ω)) H ω =
      procRecords I.reads I.pause A.pause_positive hX H ω :=
  procRecords_map I.reads I.pause A.pause_positive (rescale I h).reads
    ⟨stateLinear h, (stateLinear h).continuous⟩
    (guard_test I h hh) (score_order I h hh) hX H ω

end ValueUnits
end
end MindFormal
