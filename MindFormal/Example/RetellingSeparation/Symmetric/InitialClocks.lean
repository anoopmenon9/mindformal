import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Experiment
import MindFormal.Run.RetellingSeparation.NativeRelease
set_option linter.style.header false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem attention_read (s : ℝ) (X : PhysicalState 15 1 Unit Unit) (i : Contents) :
    (mind s).reads.attention (physicalReadState i X) =
      mindActivity X.val i + mindValue X.val i 0 ()/100 := by
  simp [mind,RationalMind.toInstance,data,RationalMind.readMap,linearRead_apply,
    physicalReadState,div_eq_mul_inv,mul_comm]

theorem output_read (s : ℝ) (X : PhysicalState 15 1 Unit Unit) (i : Contents) :
    (mind s).reads.output (physicalReadState i X) = mindActivity X.val i := by
  simp [mind,RationalMind.toInstance,data,RationalMind.readMap,linearRead_apply,
    physicalReadState]

theorem prepared_focus_qualifies (s : ℝ) :
    0 ≤ (mind s).reads.guards true preparation event := by
  norm_num [mind,RationalMind.toInstance,data,PhysicalNativeReads.guards,
    RationalMind.readMap,linearRead_apply,physicalReadState,mindActivity,mindValue,
    preparation,preparedState,initialActivity,initialValue,event]

theorem prepared_focus_wins (s : ℝ) (i : Contents) (hi : i ≠ event) :
    (mind s).reads.scores true preparation i <
      (mind s).reads.scores true preparation event := by
  change (mind s).reads.attention (physicalReadState i preparation) <
    (mind s).reads.attention (physicalReadState event preparation)
  rw [attention_read,attention_read]
  change initialActivity i+initialValue i/100 < initialActivity event+initialValue event/100
  simp only [initialActivity,initialValue,hi,ite_false]
  norm_num [event,original,replacement,acknowledgement]
  split_ifs <;> norm_num

theorem prepared_ack_qualifies (s : ℝ) :
    0 ≤ (mind s).reads.guards false preparation acknowledgement := by
  norm_num [mind,RationalMind.toInstance,data,PhysicalNativeReads.guards,
    RationalMind.readMap,linearRead_apply,physicalReadState,mindActivity,mindValue,
    preparation,preparedState,initialActivity,event,original,replacement,acknowledgement]

theorem prepared_ack_wins (s : ℝ) (i : Contents) (hi : i ≠ acknowledgement)
    (hq : 0 ≤ (mind s).reads.guards false preparation i) :
    (mind s).reads.scores false preparation i <
      (mind s).reads.scores false preparation acknowledgement := by
  by_cases he : i=event
  · subst i
    norm_num [mind,RationalMind.toInstance,data,PhysicalNativeReads.guards,
      event,original,replacement,acknowledgement,highOne,lowOne,highTwo,lowTwo] at hq
  · change (mind s).reads.output (physicalReadState i preparation) <
      (mind s).reads.output (physicalReadState acknowledgement preparation)
    rw [output_read,output_read]
    change initialActivity i < initialActivity acknowledgement
    simp only [initialActivity,he,hi,ite_false]
    norm_num [event,original,replacement,acknowledgement]
    split_ifs <;> norm_num

variable {Ω : Type*} [MeasurableSpace Ω]

theorem initial_clocks (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool)
    (ω : Ω) (H : ℝ) (hH : 0 ≤ H) :
    let R := (experiment s hs G hG use sourceQuery high preparation).supportHistory ω
    ((R.native H true).search 0).event=some (0,event) ∧
      ((R.native H false).search 0).event=some (0,acknowledgement) := by
  dsimp only
  let R := (experiment s hs G hG use sourceQuery high preparation).supportHistory ω
  have hz : R.realPath 0=preparation := by
    apply Subtype.ext
    exact experiment_initial s hs G hG use sourceQuery high preparation ω
  constructor
  · apply event_at_release _ (R.native H true).initial_release hH event
    · rw [hz]
      exact prepared_focus_qualifies s
    · intro j hj _
      rw [hz]
      exact prepared_focus_wins s j hj
  · apply event_at_release _ (R.native H false).initial_release hH acknowledgement
    · rw [hz]
      exact prepared_ack_qualifies s
    · intro j hj hq
      rw [hz] at hq ⊢
      exact prepared_ack_wins s j hj hq

end
end MindFormal.RetellingSeparation.Symmetric
