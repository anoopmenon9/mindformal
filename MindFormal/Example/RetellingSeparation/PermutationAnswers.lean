import MindFormal.Example.RetellingSeparation.PermutationObservations
import MindFormal.Example.RetellingSeparation.NativeAnswers
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.RetellingSeparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def permutedAnswer (swap : Bool) : Contents := if swap then original else replacement

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (swap : Bool) (ω : Ω)
local notation "P" => experiment s hs G hG Use.original false false Symmetric.preparation
local notation "Q" => permutedSeparationExperiment s hs G hG swap
local notation "R" => StateExperiment.supportHistory P ω
local notation "S" => StateExperiment.supportHistory Q ω
theorem symmetric_native_answers
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance) : NativeAnswers P ω original
      := by
  have h1 := Symmetric.original_native_answer s hs G hG ω hP hb
  have hr := Symmetric.complete_native_ratings s hs G hG Use.original false false ω hP hb (Or.inl
    rfl) h1
  exact native_answers P ω original h1 hr.1 hr.2

theorem permuted_native_answers
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t)) :
      NativeAnswers Q ω (permutedAnswer swap) := by
  have hPanswers := symmetric_native_answers s hs G hG ω hP hb
  apply native_answers Q ω (permutedAnswer swap)
  · rw [separation_native_events s hs G hG swap ω hP hQ hb hW false 1,hPanswers.question]
    cases swap <;> norm_num [permuteEvent,permutedAnswer,separationPermutation,
      Equiv.swap_apply_def,original,replacement,cue,source]
  · rw [separation_native_events s hs G hG swap ω hP hQ hb hW false 2,hPanswers.first]
    cases swap <;> norm_num [permuteEvent,separationPermutation,Equiv.swap_apply_def,
      highOne,original,replacement,cue,source]
  · rw [separation_native_events s hs G hG swap ω hP hQ hb hW false 3,hPanswers.second]
    cases swap <;> norm_num [permuteEvent,separationPermutation,Equiv.swap_apply_def,
      highTwo,original,replacement,cue,source]

theorem permuted_focus
    (hP : (P).own.data.toPhysicalNoiseData.Good ω)
    (hQ : (Q).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(R).driver t c| ≤ innovationAllowance)
    (hW : ∀ t ≤ horizon, (S).driver t = state (separationPermutation swap) ((R).driver t))
    (t : ℝ) (ht : t ∈ Icc 0 (horizon : ℝ)) (i : Contents) :
    (S).pulse t i=if i=event then 1 else 0 := by
  rw [separation_pulses s hs G hG swap ω hP hQ hb hW t ht,
    Symmetric.complete_native_focus s hs G hG Use.original false false ω hP hb (Or.inl rfl) t ht]
  have he : separationPermutation swap event=event := by
    cases swap <;> norm_num
      [separationPermutation,Equiv.swap_apply_def,event,original,replacement,cue,source]
  have hei : separationPermutation swap i=event ↔ i=event := by
    constructor
    · intro h
      exact (separationPermutation swap).injective (h.trans he.symm)
    · intro h
      simpa only [h] using he
  simp only [hei]
end
end MindFormal.RetellingSeparation
