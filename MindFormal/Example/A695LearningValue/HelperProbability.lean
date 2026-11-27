import MindFormal.Example.A695LearningValue.HelperNative

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem helper_preparation_common (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) (trainEnd helperBank),
      (helperRun false G hG ω).state t = (helperRun true G hG ω).state t := by
  let E := experiment (completeProgram helperBank (helperTail false))
    (complete_program_nonnegative helperBank _ (helper_tail_nonnegative false)) G hG
  let F := experiment (completeProgram helperBank (helperTail true))
    (complete_program_nonnegative helperBank _ (helper_tail_nonnegative true)) G hG
  let T : ℝ≥0 := ⟨trainEnd helperBank, (training_duration_bounds helperBank).1.le⟩
  have hT : T ≤ E.horizon := by
    change trainEnd helperBank ≤ Htot
    have hh := (training_duration_bounds helperBank).2
    dsimp [Htot, H]
    linarith
  apply A617Choice.experiments_world_before E F rfl rfl (fun _ ↦ rfl)
    overlapConstantNoise T hT hT
  intro ω t ht h
  change calendarInput (completeProgram helperBank (helperTail false)) t =
    calendarInput (completeProgram helperBank (helperTail true)) t
  rw [overlap_calendar_prefix helperBank _ ⟨ht.1, ht.2.le⟩,
    overlap_calendar_prefix helperBank _ ⟨ht.1, ht.2.le⟩]

theorem helper_probabilities (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    G.μ.real (helperHolding false G hG 0) ≤ zeta ∧
    1 - zeta ≤ G.μ.real (helperHolding true G hG 0) ∧
    1 - zeta ≤ G.μ.real (helperHolding true G hG 0 ∩ helperHolding true G hG 1) := by
  let : IsProbabilityMeasure G.μ := G.probability
  obtain ⟨alone, ham, hap, har⟩ := helper_event false G hG
  obtain ⟨dual, hdm, hdp, hdr⟩ := helper_event true G hG
  have ha : helperHolding false G hG 0 ⊆ aloneᶜ := by
    intro ω hh hg
    have hf := (helper_actual_verdict false G hG (har ω hg)).2.1.mp hh
    contradiction
  have hd : dual ⊆ helperHolding true G hG 0 ∩ helperHolding true G hG 1 := by
    intro ω hω
    have hh := helper_actual_verdict true G hG (hdr ω hω)
    exact ⟨hh.2.1.mpr rfl, hh.2.2 rfl⟩
  have hb := measureReal_mono (μ := G.μ) ha
  rw [measureReal_compl ham, probReal_univ] at hb
  have hc := measureReal_mono (μ := G.μ) hd
  refine ⟨by linarith, ?_, hdp.trans hc⟩
  exact (hdp.trans hc).trans (measureReal_mono (μ := G.μ) inter_subset_left)

theorem helper_joint_improvement (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 * zeta ≤ G.μ.real good ∧
      ∀ ω ∈ good, HelperRealization false G hG ω ∧ HelperRealization true G hG ω ∧
        ω ∉ helperHolding false G hG 0 ∧
        ω ∈ helperHolding true G hG 0 ∧ ω ∈ helperHolding true G hG 1 := by
  let : IsProbabilityMeasure G.μ := G.probability
  obtain ⟨alone, ham, hap, har⟩ := helper_event false G hG
  obtain ⟨dual, hdm, hdp, hdr⟩ := helper_event true G hG
  refine ⟨alone ∩ dual, ham.inter hdm, ?_, ?_⟩
  · have hh := measureReal_union_add_inter (μ := G.μ) (s := alone) hdm
    have hb : G.μ.real (alone ∪ dual) ≤ 1 := by
      simpa only [probReal_univ] using
        (measureReal_mono (μ := G.μ) (subset_univ (alone ∪ dual)))
    linarith
  · intro ω hω
    have ha := helper_actual_verdict false G hG (har ω hω.1)
    have hd := helper_actual_verdict true G hG (hdr ω hω.2)
    refine ⟨har ω hω.1, hdr ω hω.2, ?_, hd.2.1.mpr rfl, hd.2.2 rfl⟩
    intro hh
    have hf := ha.2.1.mp hh
    contradiction

theorem helper_reaches_before_two :
    ∃ t ∈ Ioo (0 : ℝ) 2, helperPostFlow true t 2 = 1 / 10 := by
  have hc : Continuous (fun t ↦ helperPostFlow true t 2) :=
    (continuous_apply 2).comp (helper_post_flow_continuous true)
  have h0 : helperPostFlow true 0 2 = 0 := by norm_num [helper_post_flow_initial]
  have h2 := helper_D_after_two (t := 2) (by norm_num [helperCut, H])
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) hc.continuousOn
    (show (1 / 10 : ℝ) ∈ Icc (helperPostFlow true 0 2) (helperPostFlow true 2 2) by rw [h0]; exact ⟨by norm_num, h2.le⟩)
  change helperPostFlow true t 2 = 1 / 10 at he
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he⟩
  · intro heq
    rw [← heq, h0] at he
    norm_num at he
  · intro heq
    rw [heq] at he
    linarith

end
end MindFormal.A695LearningValue
