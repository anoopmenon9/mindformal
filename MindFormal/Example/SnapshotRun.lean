import MindFormal.Example.SnapshotMind
import MindFormal.Run.SupportHistory
set_option linter.style.header false

/-! The snapshot preparations are starts of the constructed own-noise
run, with a common bounded causal world that returns the first act. -/
namespace MindFormal.SnapshotMind
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

/-- Input one at every port, increased to two at the first emitted label.
The constructor below supplies only the strict past to this read. -/
def returnRead (h : FiniteActionHistory (Fin 4)) (i : Fin 4) : ℝ :=
  if (h.val 0).2 = Sum.inl i then 2 else 1

/-- The strict-past returned input is jointly measurable in time/history. -/
theorem return_measurable : Measurable (fun p : ℝ × FiniteActionHistory (Fin 4) ↦
    returnRead (actionPast p.1 p.2)) := by
  apply Measurable.of_eval
  intro i
  have hs : Measurable (fun p : ℝ × FiniteActionHistory (Fin 4) ↦ p.2.val 0) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp measurable_snd)
  have hp : Measurable (fun p : ℝ × FiniteActionHistory (Fin 4) ↦
      (actionPast p.1 p.2).val 0) :=
    hs.ite (measurableSet_lt hs.fst measurable_fst) measurable_const
  have hl : MeasurableSet {p : ℝ × FiniteActionHistory (Fin 4) |
      ((actionPast p.1 p.2).val 0).2 = Sum.inl i} := by
    convert hp.snd ((measurableSet_singleton i).inl_image (β := Unit)) using 1
    ext p
    simp
  exact measurable_const.ite hl measurable_const

/-- The common world is bounded and strictly positive at every port. -/
theorem return_bounds (h : FiniteActionHistory (Fin 4)) :
    (∀ i, 1 ≤ returnRead h i ∧ returnRead h i ≤ 2) ∧ ‖returnRead h‖ ≤ 2 := by
  have hb (i) : 1 ≤ returnRead h i ∧ returnRead h i ≤ 2 := by
    unfold returnRead; split_ifs <;> norm_num
  refine ⟨hb, (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hb i).1])]
  exact (hb i).2

/-- At the initial cut no chronological act is in the strict past. -/
theorem return_zero (h : FiniteActionHistory (Fin 4)) (hh : ChronologicalHistory h) :
    returnRead (actionPast 0 h) = input := by
  funext i
  have hn : ¬ ((h.val 0).1 < 0 ∧ (h.val 0).2 = Sum.inl i) := by
    rintro ⟨ht, hi⟩
    exact (not_lt_of_ge (hh.1 0 i hi)) ht
  simp only [returnRead, actionPast, input]
  split_ifs with ht hi <;> simp_all [emptyActionSlot]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A common action-responsive world, admitted from its explicit read.
It has no supplied endogenous history and no prescribed winner. -/
def world (e : ℝ) (G : EquationGround Ω Coord) : ConstructedWorld (mind e) G where
  world := fun _ h _ ↦ returnRead h
  causal := {
    joint := return_measurable.comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ return_measurable.comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ h _ _ _ ↦
      ⟨2, by norm_num, fun t _ ↦ (return_bounds (actionPast t h)).2⟩ }
  nonnegative := fun _ h _ t _ i ↦ (by norm_num : (0 : ℝ) ≤ 1).trans
    ((return_bounds (actionPast t h)).1 i).1
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i))

/-- All own-noise experiment fields are constructed. The starting relation
K is the only difference between the two runs; truncation fields belong to
the solver, and do not bound or freeze the global run. -/
def experiment {e : ℝ} (he : 0 < e) (K : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 4 2 Unit Unit Coord where
  mind := mind e
  admission := admission he
  ground := G
  completed := hG
  world := world e G
  start := ⟨fun _ ↦ physicalState K, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := 1
  radius := 2
  radius_pos := by norm_num
  inputBound := 2
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ e
  bound_pos := fun _ ↦ he
  amp_bound := by
    intro c z _ _ _
    rcases c with c | (c | (c | c)) <;>
      simp [mind, RationalMind.toInstance, data, apply_ite, sq_nonneg]

/-- The computed noisy path starts at the advertised physical preparation
on every realization. There is no start-agreement hypothesis. -/
theorem own_start {e : ℝ} (he : 0 < e) (K : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((experiment he K G hG).supportHistory ω).state 0 = state K := by
  rw [physicalGlobal_state_zero]
  rfl

/-- The actual native focus schedule on this own run chooses the carrier
at zero, derived from IV and the constructed start. -/
theorem own_focus {e : ℝ} (he : 0 < e) (K : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    ((((experiment he K G hG).supportHistory ω).native H true).search 0).event =
      some (0, 3) := by
  let R := (experiment he K G hG).supportHistory ω
  let S := R.native H true
  have hstart : R.realPath 0 = physicalState K :=
    Subtype.ext (own_start he K G hG ω)
  have h := native_focus e K H H.coe_nonneg R.realPath hstart
    ((S.search 0).reindex rfl rfl S.initial_release)
  exact ((S.search 0).reindex_event rfl rfl S.initial_release).symm.trans h

/-- The focus coefficient used by the actual full equation at zero is
the derived native carrier pulse, including the half-open endpoint rule. -/
theorem own_pulse {e : ℝ} (he : 0 < e) (K : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((experiment he K G hG).supportHistory ω).pulse 0 = focus := by
  let R := (experiment he K G hG).supportHistory ω
  let S := R.native 0 true
  have hit : (S.search 0).event = some (0, 3) := own_focus he K G hG ω 0
  funext i
  have hv : (∃ k t, (S.search k).event = some (t, i) ∧ t ≤ 0 ∧ 0 < t + R.pause true) ↔
      i = 3 := by
    constructor
    · rintro ⟨k, t, hk, _, _⟩
      have hcap := native_event_index_cap S hk
      have hk0 : k = 0 := by simpa using hcap
      rw [hk0, hit] at hk
      exact (congrArg Prod.snd (Option.some.inj hk)).symm
    · rintro rfl
      exact ⟨0, 0, hit, le_rfl, by simpa using R.pause_pos true⟩
  exact if_congr hv rfl rfl

/-- On the solver's full-measure good set the causal world gives the
common initial input. The good-set membership is discharged in the chapter
theorem, not left as an unproved run-agreement premise. -/
theorem own_input {e : ℝ} (he : 0 < e) (K : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment he K G hG).own.data.toPhysicalNoiseData.Good ω) :
    ((experiment he K G hG).supportHistory ω).input 0 = input := by
  unfold PhysicalGlobalData.input
  rw [max_self, Real.toNNReal_zero]
  change (if (experiment he K G hG).own.data.toPhysicalNoiseData.Good ω then
    returnRead (actionPast 0
      ((((experiment he K G hG).supportHistory ω).toFinite 0).coupledHistory false).val)
      else 0) = input
  rw [ite_eq_left hω]
  exact return_zero _
    ((((experiment he K G hG).supportHistory ω).toFinite 0).coupledHistory false).property

/-- The solver's canonical presence derivative gives the same entire
entering field. In particular the zero entering value drift is derived
from zero presence, independent of how its gradient is represented. -/
theorem canonical_drift (e K : ℝ) :
    assembledDrift (canonicalPresenceData (mind e).drift) input focus (state K) =
      velocity := by
  rw [← drift e K]
  funext c
  rcases c with c | (c | (c | c))
  · rfl
  · rfl
  · simp [assembledDrift, canonicalPresenceData, mind, RationalMind.toInstance, data,
      EquationInstance.drift, state, mindTrace]
  · rfl

/-- Full race acceleration of the canonical field used by the solver. -/
theorem canonical_acceleration (e K : ℝ) :
    HasDerivAt (fun t : ℝ ↦
      mindActivity (assembledDrift (canonicalPresenceData (mind e).drift) input focus
        (state K + t • assembledDrift (canonicalPresenceData (mind e).drift)
          input focus (state K))) 0 -
      mindActivity (assembledDrift (canonicalPresenceData (mind e).drift) input focus
        (state K + t • assembledDrift (canonicalPresenceData (mind e).drift)
          input focus (state K))) 1) (7 * K / 180) 0 := by
  convert acceleration e K using 1
  funext t
  rw [canonical_drift, drift]
  rfl

/-- The instantaneous read uses the actual run's canonical field, input,
native pulse and initial state. It is not a noisy sample-path derivative. -/
def runAcceleration (R : PhysicalGlobalData 4 2 Unit Unit) : ℝ :=
  deriv (fun t : ℝ ↦
    mindActivity (assembledDrift R.data (R.input 0) (R.pulse 0)
      (R.state 0 + t • assembledDrift R.data (R.input 0) (R.pulse 0) (R.state 0))) 0 -
    mindActivity (assembledDrift R.data (R.input 0) (R.pulse 0)
      (R.state 0 + t • assembledDrift R.data (R.input 0) (R.pulse 0) (R.state 0))) 1) 0

/-- On the common good event the acceleration of the actual full field
is the explicitly computed value, with no field-identification premise. -/
theorem own_acceleration {e : ℝ} (he : 0 < e) (K : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment he K G hG).own.data.toPhysicalNoiseData.Good ω) :
    runAcceleration ((experiment he K G hG).supportHistory ω) = 7 * K / 180 := by
  unfold runAcceleration
  rw [own_input he K G hG ω hω, own_pulse, own_start]
  exact (canonical_acceleration e K).deriv

/-- The complete support vector of the constructed run at zero is the
same for every hidden relation K. -/
theorem own_support {e : ℝ} (he : 0 < e) (K : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment he K G hG).own.data.toPhysicalNoiseData.Good ω) :
    ((experiment he K G hG).supportHistory ω).J 0 = fun i ↦ if i = 3 then 2 else 1 := by
  unfold PhysicalGlobalData.J
  rw [own_input he K G hG ω hω, own_pulse, own_start]
  exact inputs e K

end
end MindFormal.SnapshotMind
