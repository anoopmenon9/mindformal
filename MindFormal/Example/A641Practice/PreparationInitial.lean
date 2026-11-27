import MindFormal.Example.A641Practice.PreparationProgram
import MindFormal.Run.A595Carried.FirstReturn

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem tanh_one_pos : 0 < Real.tanh 1 := by
  have h := Saturation.tanh_strictMono (by norm_num : (0:ℝ) < 1)
  simpa using h

theorem initial_score (ε noise : ℝ) (prep c : Bool) (i : Fin 6) :
    (mind ε noise).reads.scores c (initial prep) i=
      if i=favored prep then 1/2+(1/20)*Real.tanh 1
      else if i=favored (!prep) then 1/2-(1/20)*Real.tanh 1 else 0 := by
  cases c <;> cases prep <;> fin_cases i <;>
    norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,scaledPresence,pageDrive,data,RationalMind.toInstance,
      PhysicalNativeReads.scores,physicalReadState,PageFamily.score,initial,favored,mindActivity,mindValue] <;> ring

theorem initial_guard (ε noise : ℝ) (prep c : Bool) :
    0 ≤ (mind ε noise).reads.guards c (initial prep) (favored prep) := by
  cases c <;> cases prep <;>
    norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,scaledPresence,pageDrive,data,RationalMind.toInstance,
      PhysicalNativeReads.guards,physicalReadState,PageFamily.score,initial,favored,mindActivity,mindValue,min_def] <;>
    (try split_ifs) <;> linarith [tanh_one_pos]

theorem initial_events (G : PhysicalGlobalData 6 2 Unit Unit)
    {ε noise : ℝ} (prep : Bool) (hi : G.state 0=(initial prep).val)
    (hr : G.reads=(mind ε noise).reads) (H : ℝ≥0) (c : Bool) :
    ((G.native H c).search 0).event=some (0,favored prep) := by
  have hz : G.realPath 0=initial prep := Subtype.ext hi
  apply RetellingSeparation.event_at_release _ (G.native H c).initial_release H.coe_nonneg
    (favored prep)
  · rw [hr,hz]
    exact initial_guard ε noise prep c
  · intro j hj _
    rw [hr,hz,initial_score,initial_score]
    simp only [hj,ite_false,ite_true]
    split_ifs <;> linarith [tanh_one_pos]

end
end MindFormal.A641Practice.Preparation
