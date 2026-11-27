import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.PostDelayObservations
import MindFormal.Run.RetellingSeparation.ActivitySum
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

theorem trigger_activity_sum
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (hq : ∀ u ∈ Icc (0 : ℝ) t, ∀ i, (ℛ).pulse u i = if i = event then 1 else 0) :
    (ℛ).x t cue+(ℛ).x t source+(ℛ).x t promptOne+(ℛ).x t promptTwo < 8/25 := by
  have hh := activity_sum_upper (ℛ) triggers ht.1
    (fun u hu i _ ↦ hb u.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans ht.2)) _)
    (c := 63/200) (by
      rw [experiment_initial]
      norm_num [triggers, preparation, preparedState, mindActivity, initialActivity, cue, source,
        promptOne, promptTwo, event, original, replacement, acknowledgement])
    (by
      intro u hu
      have hq' : ∀ v ∈ Icc (0 : ℝ) u,∀ i,(ℛ).pulse v i = if i = event then 1 else 0 :=
        fun v hv i ↦ hq v ⟨hv.1,hv.2.trans hu.2⟩ i
      by_cases hD : u < delay
      · have hz := delay_background_zero_target s hs G hG use sourceQuery high ω hω hb hu.1 hD hq'
        have he : (∑ i ∈ triggers,(ℛ).target i u) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          exact hz u ⟨hu.1,le_rfl⟩ i (trigger_background ((mem_triggers i).mp hi)).1
        rw [he]
        norm_num
      · exact postdelay_trigger_targets s hs G hG use sourceQuery high ω hω hb
          ⟨not_lt.mp hD,hu.2.trans ht.2⟩ hq')
  have he : (∑ i ∈ triggers,mindActivity ((ℛ).state t) i) =
      (ℛ).x t cue+(ℛ).x t source+(ℛ).x t promptOne+(ℛ).x t promptTwo := by
    norm_num [triggers,cue,source,promptOne,promptTwo,PhysicalGlobalData.x]
    ring
  rw [he] at hh
  have hn : 63/200+2*(triggers.card : ℝ)*innovationAllowance < (8/25 : ℝ) := by
    norm_num [triggers,cue,source,promptOne,promptTwo,innovationAllowance,epsilon]
  exact hh.trans_lt hn

end
end MindFormal.RetellingSeparation.Symmetric
