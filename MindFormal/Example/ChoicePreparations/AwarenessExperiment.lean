import MindFormal.Example.ChoicePreparations.AwarenessMind
import MindFormal.Run.SupportRecords
import MindFormal.Run.HomogeneousActWorld
import MindFormal.Run.RestartedExcursion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Whether a finite supplied history contains an action. The world
receives this history only after strict-past restriction. -/
def acted (h : FiniteActionHistory (Fin 2)) : Prop :=
  ∃ k i, (h.val k).2 = Sum.inl i

theorem acted_measurable : MeasurableSet {h | acted h} := by
  simp only [acted, ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_eq_fun
    (((measurable_pi_apply k).comp measurable_subtype_coe).snd) measurable_const

/-- The bounded source stream: receiver 1 gets one before any action,
then two. Receiver 0 has no external input. -/
def input (h : FiniteActionHistory (Fin 2)) (i : Fin 2) : ℝ :=
  if i = 1 then 1 + if acted h then 1 else 0 else 0

theorem input_bounds (h : FiniteActionHistory (Fin 2)) :
    (0 ≤ input h) ∧ ‖input h‖ ≤ 2 := by
  constructor
  · intro i
    unfold input
    split_ifs <;> norm_num
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro i
    unfold input
    split_ifs <;> norm_num

theorem input_measurable : Measurable input := by
  apply Measurable.of_eval
  intro i
  unfold input
  split_ifs with hi
  · exact measurable_const.add (measurable_const.ite acted_measurable measurable_const)
  · exact measurable_const

/-- Strict-past actions change the sensed primary input from one to two. -/
theorem input_response (h : FiniteActionHistory (Fin 2)) :
    input h 0 = 0 ∧ (¬ acted h → input h 1 = 1) ∧
      (acted h → input h 1 = 2) := by
  refine ⟨by simp [input], ?_, ?_⟩ <;> intro hh <;> norm_num [input, hh]

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 1600000 in
-- The causal-world instance elaborates several nested product measurable spaces.
/-- All causal-world obligations are derived from the displayed bounded
strict-past rule, including its support on the primary sensed channel. -/
def world (ε : ℝ) (G : EquationGround Ω Coord) : ConstructedWorld (mind ε) G where
  world := fun _ h _ ↦ input h
  causal := {
    joint := (input_measurable.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
        (measurable_subtype_coe.comp measurable_fst.snd))
    history_progressive := fun _ ↦ (input_measurable.comp actionPast_measurable).comp
      ((measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
          (measurable_subtype_coe.comp measurable_fst.snd))
    common_bound := Filter.Eventually.of_forall fun _ _ _ _ _ ↦
      ⟨2, by norm_num, fun _ _ ↦ (input_bounds _).2⟩ }
  nonnegative := fun _ _ _ _ _ ↦ (input_bounds _).1
  off_sensed := by
    intro z h hh t ht i hi
    have hi' : i ≠ 1 := by simpa [mind, data, RationalMind.toInstance] using hi
    simp [strictPastInput, input, hi']

/-- The source's all-zero physical initial condition. -/
def zeroState : PhysicalState 2 2 Unit Unit := ⟨0, by
  constructor <;> intros <;> simp [mindActivity, mindTrace]⟩

/-- The exact constructed family on any completed independent Brownian
ground. Radius/clamp values are solver data, not restrictions on its own run. -/
def experiment (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    StateExperiment Ω 2 2 Unit Unit Coord where
  mind := mind ε
  admission := admitted hε
  ground := G
  completed := hG
  world := world ε G
  start := ⟨fun _ ↦ zeroState, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 2
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ ε + 1
  bound_pos := fun _ ↦ by linarith
  amp_bound := by
    intro c z hz hs hu
    change (∑ j, loading ε c j ^ 2) ≤ (ε+1)^2
    rcases c with c | (c | (c | c)) <;>
      simp [loading, ite_pow, abs_of_pos (show 0 < ε + 1 by linarith)] <;> nlinarith

/-- Own innovations are the original independent source coordinates,
with exactly the prescribed loading, simultaneously up to every deadline. -/
theorem own_innovations (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    ∀ᵐ z ∂G.μ, ∀ t ≤ H,
      (∀ i, (experiment ε hε G hG H).ownPath t z (.inr (.inl i)) =
        ε * G.brownian (.inr (.inl i)) t z) ∧
      (∀ i b, (experiment ε hε G hG H).ownPath t z (.inr (.inr (.inl (i,b,())))) =
        G.brownian (.inr (.inr (.inl (i,b,())))) t z) ∧
      (∀ i j, (experiment ε hε G hG H).ownPath t z (.inl (i,j)) =
        G.brownian (.inl (i,j)) t z) := by
  filter_upwards [(experiment ε hε G hG H).ownPath_constant (constant ε)] with z hz t ht
  refine ⟨fun i ↦ ?_, fun i b ↦ ?_, fun i j ↦ ?_⟩ <;>
    rw [hz t ht] <;> simp [loadedSum, constant, loading, experiment]

end
end MindFormal.ChoicePreparations.Awareness
