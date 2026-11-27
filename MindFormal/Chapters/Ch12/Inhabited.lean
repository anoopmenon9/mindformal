import MindFormal.Example.ComparisonCorner
import MindFormal.Chapters.Ch12.Nonclosure
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- The nonclosure branch hypotheses are met by the admitted base mind.
Its quiet scores and constant gain make this only an inhabitation test;
the general perturbation theorem itself imposes neither restriction. -/
theorem comparisonCorner_nonclosure :
    let d := (baseInstance (1 / 10000)).drift
    let s := comparisonCornerStart.val
    let s' := Judgment.shiftRelation s 0 0 (1 / 100)
    PhysicalMindState s' ∧ mindActivity s' = mindActivity s ∧
      assembledDrift d (fun _ ↦ 1) 0 s (.inr (.inl 0)) <
        assembledDrift d (fun _ ↦ 1) 0 s' (.inr (.inl 0)) := by
  refine ⟨(Judgment.shiftRelation_physical _ comparisonCornerStart.property 0 0 _).1, ?_⟩
  apply Judgment.activity_drift_nonclosure
  · exact fun _ ↦ rfl
  · norm_num
  · norm_num [comparisonCornerStart, mindActivity]
  · norm_num [baseInstance, EquationInstance.drift, rawInput, comparisonCornerStart,
      mindRelation, mindActivity]
  · norm_num [baseInstance, EquationInstance.drift, assembledInputs, rawInput,
      comparisonCornerStart, mindRelation, mindActivity, pool, oneContentDriftData,
      Fin.sum_univ_one]

end
end MindFormal
