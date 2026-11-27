import MindFormal.Example.A617Settling.ResidualAdapted
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The actual input and unfinished pulse along every full-state residual
continuation. The finite solver is reused, including its native records. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem residual_history_past (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H K : ℝ≥0) (h : H ≤ K) (s : A595Continuing.GroupState A)
    (w : A595Continuing.GroupSource A) (c : A × Bool) :
    actionPast H ((residualSegment ε hε G complete K s w).history c).val =
      actionPast H ((residualSegment ε hε G complete H s w).history c).val := by
  let D := residualSegment ε hε G complete K s w
  let u : HorizonTime (K : ℝ) := ⟨H, H.coe_nonneg, h⟩
  have hp := residual_prefix_history_past D u D.path D.history
    (residual_group_full_solution D).2 c
  rw [(residual_group_horizon D u).2] at hp
  exact hp

theorem residual_input_before (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H K : ℝ≥0) (h : H ≤ K) (s : A595Continuing.GroupState A)
    (w : A595Continuing.GroupSource A) (a : A) :
    EqOn ((residualSegment ε hε G complete H s w).input
        (residualSegment ε hε G complete H s w).history a)
      ((residualSegment ε hε G complete K s w).input
        (residualSegment ε hε G complete K s w).history a) (Ico 0 (H : ℝ)) := by
  intro t ht
  rw [ResidualGroupData.input, ResidualGroupData.input,
    physical_group_input, physical_group_input]
  simp only [max_eq_left ht.1]
  have hp :
      (fun b ↦ actionPast t ((residualSegment ε hε G complete H s w).history (b,false)).val) =
      (fun b ↦ actionPast t ((residualSegment ε hε G complete K s w).history (b,false)).val) := by
    funext b
    have hh := congrArg (actionPast t)
      (residual_history_past ε hε G complete H K h s w (b,false))
    simpa only [actionPast_comp, min_eq_left ht.2.le] using hh.symm
  change (fun _ : Fin 1 ↦ A595Continuing.received (A595Continuing.advanceBits s.2
      (fun b ↦ actionPast t ((residualSegment ε hε G complete H s w).history (b,false)).val)) a) =
    (fun _ : Fin 1 ↦ A595Continuing.received (A595Continuing.advanceBits s.2
      (fun b ↦ actionPast t ((residualSegment ε hε G complete K s w).history (b,false)).val)) a)
  rw [hp]

theorem residual_pulse_before (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H K : ℝ≥0) (h : H ≤ K) (s : A595Continuing.GroupState A)
    (w : A595Continuing.GroupSource A) (a : A) :
    EqOn ((residualSegment ε hε G complete H s w).pulse
        (residualSegment ε hε G complete H s w).history a)
      ((residualSegment ε hε G complete K s w).pulse
        (residualSegment ε hε G complete K s w).history a) (Ico 0 (H : ℝ)) := by
  intro t ht
  exact residualPulse_before _ _ _ _
    (residual_history_past ε hε G complete H K h s w (a,true)).symm ht.2

def residualInput (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A)
    (t : ℝ) : Fin 1 → ℝ :=
  let D := residualSegment ε hε G complete (t.toNNReal + 1) s w
  D.input D.history a t

def residualPulsePath (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A)
    (t : ℝ) : Fin 1 → ℝ :=
  let D := residualSegment ε hε G complete (t.toNNReal + 1) s w
  D.pulse D.history a t

theorem residual_fields_before (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A)
    (H : ℝ≥0) :
    EqOn (residualInput ε hε G complete s w a)
      ((residualSegment ε hε G complete H s w).input
        (residualSegment ε hε G complete H s w).history a) (Ico 0 (H : ℝ)) ∧
    EqOn (residualPulsePath ε hε G complete s w a)
      ((residualSegment ε hε G complete H s w).pulse
        (residualSegment ε hε G complete H s w).history a) (Ico 0 (H : ℝ)) := by
  have he (t : ℝ) (ht : t ∈ Ico 0 (H : ℝ)) :
      t ∈ Ico (0 : ℝ) ((t.toNNReal + 1 : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal t ht.1] using
      (show t ∈ Ico (0 : ℝ) (t + 1) from ⟨ht.1, by linarith⟩)
  constructor <;> intro t ht
  · rcases le_total (t.toNNReal + 1) H with h | h
    · exact residual_input_before ε hε G complete _ _ h s w a (he t ht)
    · exact (residual_input_before ε hε G complete _ _ h s w a ht).symm
  · rcases le_total (t.toNNReal + 1) H with h | h
    · exact residual_pulse_before ε hε G complete _ _ h s w a (he t ht)
    · exact (residual_pulse_before ε hε G complete _ _ h s w a ht).symm

end
end MindFormal.A617Settling
