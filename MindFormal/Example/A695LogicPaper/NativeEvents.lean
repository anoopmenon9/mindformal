import MindFormal.Example.A695LogicPaper.World
import MindFormal.Example.A695LogicPaper.Fields
import MindFormal.Example.TaskPreparations.ReturnSemantics

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.Live
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open Set MeasureTheory A617Judgment.EpisodeFamily NativeCore
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A genuine native qualification, followed by a return on the actual
strict-past record. No winning label or event time is supplied. -/
theorem native_events (P : Parameters) (ε α : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hα : 0 < α) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
    (hg : (liveExperiment P ε α hε hε1 hα B hB H W).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) (htH : t+1/24 ≤ H)
    (hactive : ∃ i,α+2*ε < mindActivity
      (((liveExperiment P ε α hε hε1 hα B hB H W).supportHistory ω).state t) i) :
    let E := liveExperiment P ε α hε hε1 hα B hB H W
    let G := E.supportHistory ω
    ∃ tf ifocus ta iact,
      tf ∈ Icc (0:ℝ) t ∧ ((G.native H true).search 0).event=some (tf,ifocus) ∧
      ta ∈ Icc (0:ℝ) t ∧ ((G.native H false).search 0).event=some (ta,iact) ∧
      ta+1/48 < H ∧
      actReturn ε (ta+1/48,actionPast (ta+1/48)
        (((G.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε ∧
      G.input (ta+1/48) iact=
        W.world (ta+1/48) (actionPast (ta+1/48)
          (((G.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) ω iact+ε := by
  intro E G
  obtain ⟨i,hi⟩ := hactive
  have hscore := PageFamily.score_error hε (physicalReadState i (G.realPath t))
  change |PageFamily.score ε (physicalReadState i (G.realPath t))-
    mindActivity (G.state t) i| < 2*ε at hscore
  have hf : 0 ≤ G.reads.guards true (G.realPath t) i := by
    change 0 ≤ min (mindActivity (G.state t) i-α)
      (PageFamily.score ε (physicalReadState i (G.realPath t))-α/2)
    have hl := (abs_lt.mp hscore).1
    exact le_min (by linarith) (by linarith)
  have ha : 0 ≤ G.reads.guards false (G.realPath t) i := by
    change 0 ≤ PageFamily.score ε (physicalReadState i (G.realPath t))-α/2
    linarith [(abs_lt.mp hscore).1]
  have htH' : t ≤ H := by linarith
  obtain ⟨tf,ifocus,hef,htf⟩ := native_qualified_by ((G.native H true).search 0)
    ⟨by rw [(G.native H true).initial_release]; exact ht,htH'⟩ i hf
  obtain ⟨ta,iact,hea,hta⟩ := native_qualified_by ((G.native H false).search 0)
    ⟨by rw [(G.native H false).initial_release]; exact ht,htH'⟩ i ha
  have htf0 : 0 ≤ tf := by
    have hh := ((G.native H true).search 0).attained tf ifocus hef
    simpa only [(G.native H true).initial_release] using hh.1
  have hta0 : 0 ≤ ta := by
    have hh := ((G.native H false).search 0).attained ta iact hea
    simpa only [(G.native H false).initial_release] using hh.1
  have hr0 : 0 ≤ ta+1/48 := by linarith
  have hmark : TaskPreparations.pulseMark (1/24) (ta+1/48)
      (actionPast (ta+1/48)
        (((G.toFinite (ta+1/48).toNNReal).coupledHistory false).val))=Sum.inl iact := by
    rw [TaskPreparations.physical_history_native]
    apply TaskPreparations.pulseMark_native _ 0 ta iact _ (1/24) (ta+1/48)
      (by change (1/24:ℝ) ≤ 1/8; norm_num) ⟨by linarith,by linarith⟩
    rw [Real.coe_toNNReal _ hr0]
    exact TaskPreparations.native_event_at_later_horizon G H (ta+1/48) ta false 0 iact
      hea (by linarith)
  have hreturn : actReturn ε (ta+1/48,actionPast (ta+1/48)
      (((G.toFinite (ta+1/48).toNNReal).coupledHistory false).val)) iact=ε := by
    simp only [actReturn,hmark,ite_true]
  refine ⟨tf,ifocus,ta,iact,⟨htf0,htf⟩,hef,⟨hta0,hta⟩,hea,by linarith,hreturn,?_⟩
  rw [physicalGlobal_input_eq G (ta+1/48).toNNReal (ta+1/48) ⟨hr0,by simp⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left hr0]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    (liveWorld P ε α hε hα B W).world (ta+1/48) _ ω else 0) iact=_
  rw [ite_eq_left hg]
  change _+actReturn ε _ iact=_+ε
  rw [hreturn]

end
end MindFormal.A695LogicPaper.Live
