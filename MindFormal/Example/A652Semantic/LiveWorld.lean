import MindFormal.Example.A652Semantic.LivePrimitives
import MindFormal.Example.TaskPreparations.Returns
import MindFormal.Run.ReceiptTiming.World

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A652Semantic
noncomputable section
open Set MeasureTheory A617Judgment.EpisodeFamily
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def actReturn (ε : ℝ) (p : ℝ × FiniteActionHistory (Fin 4)) (i : Fin 4) : ℝ :=
  if TaskPreparations.pulseMark (1/24) p.1 p.2=Sum.inl i then ε else 0

theorem actReturn_measurable (ε : ℝ) : Measurable (actReturn ε) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite
    ((measurableSet_singleton (Sum.inl i)).preimage (TaskPreparations.pulseMark_measurable (1/24)))
    measurable_const measurable_const

theorem actReturn_bound {ε : ℝ} (hε : 0 ≤ ε)
    (p : ℝ × FiniteActionHistory (Fin 4)) (i : Fin 4) :
    0 ≤ actReturn ε p i ∧ actReturn ε p i ≤ ε := by
  unfold actReturn
  split_ifs <;> simp [hε]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The external acquired episode/card stream and the most recent actual
act's finite return are read on the same strict-past native record. -/
def liveWorld (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α)
    (B : EquationGround Ω (Coord 4)) (W : ConstructedWorld (mind P) B) :
    ConstructedWorld (liveMind P ε α hε hα) B := by
  let Z := ReceiptTiming.boundedHistoryWorld (liveMind P ε α hε hα) B rfl
    (actReturn ε) (actReturn_measurable ε) ε hε.le (actReturn_bound hε.le)
  refine {
    world := fun t h ω ↦ W.world t h ω+Z.world t h ω
    causal := {
      joint := W.causal.joint.add Z.causal.joint
      history_progressive := fun H ↦
        (W.causal.history_progressive H).add (Z.causal.history_progressive H)
      common_bound := ?_ }
    nonnegative := fun ω h hh t ht ↦ add_nonneg (W.nonnegative ω h hh t ht)
      (Z.nonnegative ω h hh t ht)
    off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (Finset.mem_univ i)) }
  filter_upwards [W.causal.common_bound] with ω hω
  intro h hh H hH
  obtain ⟨U,hU,hb⟩ := hω h hh H hH
  refine ⟨U+ε,add_nonneg hU hε.le,fun t ht ↦ ?_⟩
  have hz : ‖Z.world t (actionPast t h) ω‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro i
    change |actReturn ε (t,actionPast t h) i| ≤ ε
    rw [abs_of_nonneg (actReturn_bound hε.le _ i).1]
    exact (actReturn_bound hε.le _ i).2
  exact (norm_add_le _ _).trans (add_le_add (hb t ht) hz)

def liveBound (P : Parameters) : LiveCoord → ℝ
  | .inl _ => P.sW
  | .inr (.inl _) => P.sx
  | .inr (.inr (.inl _)) => P.sv
  | .inr (.inr (.inr _)) => P.sx

theorem liveBound_pos (P : Parameters) (c : LiveCoord) : 0 < liveBound P c := by
  rcases c with ij | (i | (iba | il))
  · exact P.sW_pos
  · exact P.sx_pos
  · exact P.sv_pos
  · exact P.sx_pos

def liveExperiment (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) :
    StateExperiment Ω 4 2 Unit Unit (Coord 4) where
  mind := liveMind P ε α hε hα
  admission := live_admission P ε α hε hε1 hα
  ground := B
  completed := hB
  world := liveWorld P ε α hε hα B W
  start := ⟨fun _ ↦ PageFamily.zeroState,measurable_const⟩
  start_sq := by let := B.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := liveBound P
  bound_pos := liveBound_pos P
  amp_bound := by
    intro c z _ _ _
    change (∑ j,(liveMatrix P c j)^2) ≤ (liveBound P c)^2
    have he : (∑ j,(liveMatrix P c j)^2) = (liveScale P c)^2 := by
      simp only [liveMatrix,ite_pow,zero_pow (by decide : (2:ℕ) ≠ 0)]
      rw [Finset.sum_eq_single (liveSource c)]
      · simp only [ite_true]
      · intro j _ hj
        simp only [hj,ite_false]
      · simp
    rw [he]
    rcases c with ij | (i | (iba | il))
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · simpa only [liveScale,liveBound,zero_pow (by decide : (2:ℕ) ≠ 0)] using sq_nonneg P.sx

theorem live_start (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) (B : EquationGround Ω (Coord 4)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω) :
    ((liveExperiment P ε α hε hε1 hα B hB H W).supportHistory ω).state 0=0 := by
  rw [physicalGlobal_state_zero]
  rfl

end
end MindFormal.A652Semantic
