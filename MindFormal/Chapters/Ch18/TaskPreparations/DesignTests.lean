import MindFormal.Chapters.Ch18.TaskPreparations.DesignReports
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The design conclusions state the external tests on the emitted answer,
with the full retained first-mark law and the two individual feature deletions. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω (Coord 10)) (hG : CompletedEquationGround G)

theorem design_original_effective :
    let E := designExperiment (4 / 25) (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
    1 - fullFailure 10 ≤ G.μ.real {ω | ∃ i,
      FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω) = some i ∧
        designOriginal (emittedString i) ∧ designEffective (emittedString i)} ∧
    1 - fullFailure 10 ≤
      ∫ ω, designScore (FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω)) ∂G.μ := by
  let := G.probability
  have hp := design_high G hG
  refine ⟨hp.1.trans (measureReal_mono (μ := G.μ) ?_), hp.2⟩
  intro ω hω
  refine ⟨6, (first_mark_label _ _ _ _).mpr hω, ?_, ?_⟩
  · simpa [emittedString] using design_external_tests.2.2.2.2.2
  · simpa [emittedString] using design_external_tests.2.2.2.2.1

theorem design_familiar_effective :
    let E := designExperiment (1 / 10) (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
    1 - fullFailure 10 ≤ G.μ.real {ω |
      FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω) = some 4 ∧
        emittedString 4 = familiarString ∧ designEffective (emittedString 4) ∧
          ¬ designOriginal (emittedString 4)} ∧
    (∫ ω, designScore (FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω)) ∂G.μ) ≤
      fullFailure 10 := by
  let := G.probability
  have hp := design_low G hG
  refine ⟨hp.1.trans (measureReal_mono (μ := G.μ) ?_), hp.2⟩
  intro ω hω
  refine ⟨(first_mark_label _ _ _ _).mpr hω, by simp [emittedString], ?_, ?_⟩
  · simpa [emittedString] using design_external_tests.1
  · simpa [emittedString] using design_external_tests.2.1

theorem design_both_features_necessary :
    (let E := designExperiment (4 / 25) 0 (1 / 10) (by norm_num) (by norm_num) G hG;
      1 - fullFailure 10 ≤ G.μ.real {ω | ∀ t ∈ Icc (0 : ℝ) 10,
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) 6 <
          E.mind.reads.actionBar}) ∧
    (let E := designExperiment (4 / 25) (1 / 10) 0 (by norm_num) (by norm_num) G hG;
      1 - fullFailure 10 ≤ G.μ.real {ω | ∀ t ∈ Icc (0 : ℝ) 10,
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) 6 <
          E.mind.reads.actionBar}) :=
  ⟨design_feature_deleted G hG 0 (1 / 10) (by norm_num) (by norm_num) (by norm_num),
    design_feature_deleted G hG (1 / 10) 0 (by norm_num) (by norm_num) (by norm_num)⟩

end
end MindFormal.TaskPreparations
