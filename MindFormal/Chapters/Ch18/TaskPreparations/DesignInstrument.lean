import MindFormal.Chapters.Ch18.TaskPreparations.ReadAlgebra
set_option linter.style.header false
set_option maxRecDepth 8192

/-! The independently fixed strings, corpus, constraint and bounded score of MT18.5,
applied to the chapter's existing first-mark read. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

def familiarString : List Bool := [true, false, true, false]
def novelString : List Bool := [true, false, false, true]
def junkString : List Bool := [true, true, true, true]
def designCorpus : List (List Bool) :=
  List.replicate 98 familiarString ++ [novelString, junkString]
def designEffective (s : List Bool) : Prop :=
  s.length = 4 ∧ s.count true = 2 ∧ s.IsChain (fun a b ↦ a = false ∨ b = false)
def designFrequency (s : List Bool) : ℝ := (designCorpus.count s : ℝ) / 100
def designOriginal (s : List Bool) : Prop := designFrequency s ≤ 1 / 50
def emittedString (i : Fin 10) : List Bool :=
  if i = 4 then familiarString else if i = 5 then junkString else
    if i = 6 then novelString else []
def designScore (mark : Option (Fin 10)) : ℝ := by
  classical
  exact match mark with
  | none => 0
  | some i => if designEffective (emittedString i) ∧ designOriginal (emittedString i) then 1 else 0

theorem design_corpus_size : designCorpus.length = 100 := by
  norm_num [designCorpus]

theorem design_external_tests :
    designEffective familiarString ∧ ¬ designOriginal familiarString ∧
    ¬ designEffective junkString ∧ designOriginal junkString ∧
    designEffective novelString ∧ designOriginal novelString := by
  have counts : designCorpus.count familiarString = 98 ∧ designCorpus.count junkString = 1 ∧
      designCorpus.count novelString = 1 := by decide
  refine ⟨by unfold designEffective familiarString; decide, ?_,
    by unfold designEffective junkString; decide, ?_,
    by unfold designEffective novelString; decide, ?_⟩ <;>
    norm_num [designOriginal, designFrequency, counts.1, counts.2.1, counts.2.2]

theorem design_score_eq (mark : Option (Fin 10)) :
    designScore mark = if mark = some 6 then 1 else 0 := by
  classical
  cases mark with
  | none => rfl
  | some i =>
      rcases design_external_tests with ⟨hF, hnF, hnJ, hJ, hN, hnN⟩
      have hnil : ¬ designEffective [] := by simp [designEffective]
      fin_cases i <;>
        simp [designScore, emittedString, hF, hnF, hnJ, hJ, hN, hnN, hnil]

theorem design_score_bounded (mark : Option (Fin 10)) :
    0 ≤ designScore mark ∧ designScore mark ≤ 1 := by
  rw [design_score_eq]
  split_ifs <;> norm_num

theorem design_expected_score {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω 10 2 Unit Unit (Coord 10)) (H : ℝ≥0) :
    (∫ ω, designScore (FourReads.firstMark (fun k ↦ E.supportRecord H false k ω)) ∂E.ground.μ) =
      E.ground.μ.real {ω | (E.supportRecord H false 0 ω).2 = Sum.inl 6} := by
  let := E.ground.probability
  have he : (fun ω ↦ designScore (FourReads.firstMark (fun k ↦ E.supportRecord H false k ω))) =
      {ω | (E.supportRecord H false 0 ω).2 = Sum.inl 6}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    rw [design_score_eq]
    simp only [Set.indicator_apply, mem_ofPred_eq, first_mark_label]
  rw [he, integral_indicator (record_label_measurable E H 0 6)]
  simp

end
end MindFormal.TaskPreparations
