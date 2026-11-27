import MindFormal.Example.A617Settling.ResidualJoint
import MindFormal.Run.A617Settling.ClosedRecord
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The full residual records, received input, and unfinished pulse use
only the original information at their observation horizon. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {A : Type} [Fintype A] [Nonempty A]
variable {Ω : Type*} [MeasurableSpace Ω]

theorem residual_history_closed_censor (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (H K : ℝ≥0) (h : H ≤ K) (s : A595Continuing.GroupState A)
    (w : A595Continuing.GroupSource A) (c : A × Bool) :
    ((residualSegment ε hε G complete H s w).history c).val =
      censorHistory H ((residualSegment ε hε G complete K s w).history c).val := by
  let D := residualSegment ε hε G complete K s w
  let u : HorizonTime (K : ℝ) := ⟨H, H.coe_nonneg, h⟩
  rw [(residual_group_full_solution _).2 c, (residual_group_full_solution D).2 c]
  apply native_history_closed_censor
  intro k
  exact residual_group_horizon_records D u c k

theorem residual_history_adapted (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (H : ℝ≥0) :
    Measurable[G.filtration H]
      (fun ω ↦ (residualSegment ε hε G complete H s (residualSources G ω)).history) := by
  let hB := A595Continuing.sourceLaw_empty G
  have hsource j t := (hB.continuousSources_adapted complete j (min t H)).mono
    (G.filtration.mono (min_le_right _ _)) le_rfl
  have hw : Measurable[G.filtration H]
      (fun ω j ↦ SourceReplay.stopped H (residualSources G ω j)) := by
    let : MeasurableSpace Ω := G.filtration H
    apply Measurable.of_eval
    intro j
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact hsource j t
  let P := A595Continuing.groupProgram .settling ε hε G complete H
  have he (ω : Ω) :
      (residualSegment ε hε G complete H s (residualSources G ω)).history =
        (P.residual (s, fun j ↦ SourceReplay.stopped H (residualSources G ω j))).history :=
    congrArg (fun D : ResidualGroupData A (H : ℝ) (fun _ ↦ 1) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) ↦ D.history)
      (residual_stopped_segment ε hε G complete H s (residualSources G ω)).symm
  let : MeasurableSpace Ω := G.filtration H
  have hm := P.constructed_measurable.1.comp ((measurable_const (a := s)).prodMk hw)
  convert hm using 1
  funext ω
  exact he ω

theorem residual_input_on_closed (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A)
    (H t : ℝ≥0) (ht : t ≤ H) :
    residualInput ε hε G complete s w a t =
      (residualSegment ε hε G complete H s w).input
        (residualSegment ε hε G complete H s w).history a t := by
  unfold residualInput
  dsimp only
  rw [Real.toNNReal_coe]
  rw [ResidualGroupData.input, ResidualGroupData.input, physical_group_input,
    physical_group_input, max_eq_left t.coe_nonneg]
  have hp :
      (fun b ↦ actionPast t ((residualSegment ε hε G complete (t + 1) s w).history
        (b,false)).val) =
      (fun b ↦ actionPast t ((residualSegment ε hε G complete H s w).history
        (b,false)).val) := by
    funext b
    rw [residual_history_past ε hε G complete t (t + 1) (by simp) s w (b,false),
      residual_history_past ε hε G complete t H ht s w (b,false)]
  change (fun _ : Fin 1 ↦ A595Continuing.received (A595Continuing.advanceBits s.2
      (fun b ↦ actionPast t ((residualSegment ε hε G complete (t + 1) s w).history
        (b,false)).val)) a) =
    (fun _ : Fin 1 ↦ A595Continuing.received (A595Continuing.advanceBits s.2
      (fun b ↦ actionPast t ((residualSegment ε hε G complete H s w).history
        (b,false)).val)) a)
  rw [hp]

theorem residual_pulse_on_closed (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (w : A595Continuing.GroupSource A) (a : A)
    (H t : ℝ≥0) (ht : t ≤ H) :
    residualPulsePath ε hε G complete s w a t =
      (residualSegment ε hε G complete H s w).pulse
        (residualSegment ε hε G complete H s w).history a t := by
  have hh (K : ℝ≥0) (hK : t ≤ K) :
      historyPulse 1 ((residualSegment ε hε G complete K s w).history (a,true)).val t =
        historyPulse 1 ((residualSegment ε hε G complete t s w).history (a,true)).val t := by
    rw [residual_history_closed_censor ε hε G complete t K hK s w (a,true)]
    exact (GroupsWorld.historyPulse_censorHistory _ 1 le_rfl).symm
  unfold residualPulsePath
  dsimp only
  rw [Real.toNNReal_coe]
  rw [ResidualGroupData.pulse, ResidualGroupData.pulse]
  change residualPulse ((s.1 a).2.1) 1 _ t = residualPulse ((s.1 a).2.1) 1 _ t
  funext i
  change max _ (historyPulse 1 _ t i) = max _ (historyPulse 1 _ t i)
  rw [congrFun (hh (t + 1) (by simp)) i, congrFun (hh H ht) i]

namespace Residual

theorem native_input_progressive (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    Progressive G.filtration (fun t ω ↦ (native ε hε G complete s a ω).input t) := by
  intro H
  let R := fun ω ↦ (residualSegment ε hε G complete H s (residualSources G ω)).history
  let X := fun t ω ↦ (native ε hε G complete s a ω).input t
  have hh := residual_history_adapted ε hε G complete s H
  have he (p : Iic H × Ω) : X p.1 p.2 =
      fun _ : Fin 1 ↦ A595Continuing.received (A595Continuing.advanceBits s.2
        (fun b ↦ actionPast (p.1 : ℝ≥0) ((R p.2) (b,false)).val)) a := by
    change residualInput ε hε G complete s (residualSources G p.2) a p.1 = _
    rw [residual_input_on_closed ε hε G complete s (residualSources G p.2) a H p.1 p.1.2,
      ResidualGroupData.input, physical_group_input, max_eq_left p.1.1.coe_nonneg]
    rfl
  let : MeasurableSpace Ω := G.filtration H
  have hm : Measurable (fun p : Iic H × Ω ↦
      (fun b ↦ actionPast (p.1 : ℝ≥0) (((R p.2) (b,false)).val))) := by
    apply Measurable.of_eval
    intro b
    exact actionPast_measurable.comp
      ((measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        ((measurable_subtype_coe.comp ((measurable_pi_apply (b,false)).comp hh)).comp
          measurable_snd))
  have hb := A595Continuing.advanceBits_measurable.comp ((measurable_const (a := s.2)).prodMk hm)
  have hv : Measurable (fun p : Iic H × Ω ↦
      A595Continuing.received (A595Continuing.advanceBits s.2
        (fun b ↦ actionPast (p.1 : ℝ≥0) ((R p.2) (b,false)).val)) a) :=
    (A595Continuing.received_measurable a).comp hb
  change StronglyMeasurable (fun p : Iic H × Ω ↦ X p.1 p.2)
  apply Measurable.stronglyMeasurable
  apply Measurable.of_eval
  intro i
  simpa only [he] using hv

theorem native_pulse_progressive (ε : ℝ) (hε : 0 < ε)
    (G : EquationGround Ω (A × UnconfinedLearning.Coord)) (complete : CompletedEquationGround G)
    (s : A595Continuing.GroupState A) (a : A) :
    Progressive G.filtration (fun t ω ↦ (native ε hε G complete s a ω).pulse t) := by
  intro H
  let R := fun ω ↦ (residualSegment ε hε G complete H s (residualSources G ω)).history
  let X := fun t ω ↦ (native ε hε G complete s a ω).pulse t
  have hh := residual_history_adapted ε hε G complete s H
  have he (p : Iic H × Ω) : X p.1 p.2 =
      residualPulse ((s.1 a).2.1) 1 (((R p.2) (a,true)).val) p.1 := by
    change residualPulsePath ε hε G complete s (residualSources G p.2) a p.1 = _
    rw [residual_pulse_on_closed ε hε G complete s (residualSources G p.2) a H p.1 p.1.2]
    rfl
  let : MeasurableSpace Ω := G.filtration H
  have hm : Measurable (fun p : Iic H × Ω ↦
      residualPulse ((s.1 a).2.1) 1 (((R p.2) (a,true)).val) (p.1 : ℝ≥0)) :=
    (residualPulse_joint_measurable 1).comp
    (((measurable_const (a := (s.1 a).2.1)).prodMk
      ((measurable_subtype_coe.comp ((measurable_pi_apply (a,true)).comp hh)).comp
        measurable_snd)).prodMk
      (measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)))
  change StronglyMeasurable (fun p : Iic H × Ω ↦ X p.1 p.2)
  convert hm.stronglyMeasurable using 1
  funext p
  exact he p

end Residual
end
end MindFormal.A617Settling
