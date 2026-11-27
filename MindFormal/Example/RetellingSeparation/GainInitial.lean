import MindFormal.Example.RetellingSeparation.GainDynamics
import MindFormal.Example.RetellingSeparation.DelayFocus
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (high : Bool) (ω : Ω)
local notation "E" => experiment s hs G hG use false high preparation
local notation "R" => StateExperiment.supportHistory E ω

theorem initial_positive_writer
    (hu : use = Use.original ∨ use = Use.switched)
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance) :
    writerFactor (R).data.β (actualPresence R cue 0) ((R).x 0 original)
      (actualError R original 0) ((R).W 0 original cue)=79/40 := by
  have h0D : (0:ℝ) ∈ Ico (0:ℝ) delay := ⟨le_rfl,by linarith [delay_gt]⟩
  have hinput := actual_delay_input s hs G hG use false high ω hω 0 h0D
  have hp := delay_native_focus s hs G hG use false high ω hω hb 0 ⟨le_rfl,h0D.2.le⟩ original
  have he : actualError R original 0=5 := by
    unfold actualError
    change drive ((R).input 0 original) ((R).pulse 0 original) (mindValue ((R).state 0) original)-
      (∑ j,mindRelation ((R).state 0) original j*mindActivity ((R).state 0) j)=5
    rw [experiment_initial,hinput,hp]
    rcases hu with rfl | rfl <;>
      norm_num [mind,RationalMind.toInstance,data,EquationInstance.drift,delayInput,ordinaryInput,
        drive,initialValue,initialActivity,initialRelation,preparation,preparedState,
        mindValue,mindActivity,mindRelation,event,original,replacement,cue,source,primary,
        highOne, highTwo, lowOne, lowTwo, promptOne, promptTwo, acknowledgement,
          Saturation.magnitude, Saturation.ratio, Fin.sum_univ_succ]
  rw [he]
  have hp0 : actualPresence R cue 0=1 :=
    trace_plateaus s hs G hG use false high ω hb 0 (by norm_num) cue
  rw [hp0]
  change writerFactor ((1/2:ℚ):ℝ) 1
    (mindActivity ((R).state 0) original) 5 (mindRelation ((R).state 0) original cue)=79/40
  rw [experiment_initial]
  norm_num [writerFactor,mindActivity,mindRelation,preparation,preparedState,
    initialActivity,initialRelation,original,replacement,event,cue,source]

theorem initial_accelerated_writer
    (hu : use = Use.original ∨ use = Use.switched)
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance) :
    assembledDrift (R).data ((R).input 0) ((R).pulse 0) ((R).state 0) (.inl (original,cue))=
      (if high then (5/3:ℝ) else 3/2)*(79/40) := by
  rw [actual_writer_drift]
  change actualGain R 0 * writerFactor (R).data.β (actualPresence R cue 0) ((R).x 0 original)
    (actualError R original 0) ((R).W 0 original cue)=_
  rw [initial_positive_writer s hs G hG use high ω hu hω hb,
    actual_gain_initial s hs G hG use false high ω hω hb]
end
end MindFormal.RetellingSeparation
