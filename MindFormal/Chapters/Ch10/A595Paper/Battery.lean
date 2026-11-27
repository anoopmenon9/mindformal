import MindFormal.Chapters.Ch10.A595Paper.NativeProgram

set_option linter.style.header false
set_option maxRecDepth 10000

namespace MindFormal.A595Paper
noncomputable section
open Set MeasureTheory Logic
open Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
  (complete : CompletedEquationGround ground)
  (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values)

theorem native_battery_event :
    ∃ good : Set Ω, MeasurableSet good ∧ (99 / 100 : ℝ) ≤ ground.μ.real good ∧
      ∀ ω ∈ good, ∀ c : Case,
        ProgramTrace ((queryExperiment ground complete v c.1 c.2).supportHistory ω) c.1 c.2 := by
  let := ground.probability
  choose good hm hp hg using fun c : Case ↦ query_event ground complete v c.1 c.2
  have hb (c : Case) : ground.μ.real (good c)ᶜ ≤ 1 / 51200 := by
    have hc := probReal_add_probReal_compl (μ := ground.μ) (hm c)
    linarith [hp c]
  obtain ⟨all, ha, _, hh, hmass⟩ := finite_certificate_event ground.μ
    univ MeasurableSet.univ (ε := 0) (by simp)
    (fun c : Case ↦ (good c)ᶜ) (fun _ ↦ (1 / 51200 : ℝ)) hb
    (Filter.Eventually.of_forall fun _ : Ω ↦ True.intro)
  refine ⟨all, ha, ?_, fun ω hω c ↦ hg c ω ?_⟩
  · norm_num [Case] at hmass
    exact hmass
  · exact Classical.not_not.mp ((hh ω hω).2 c)

theorem native_answer_measurable (query profile : ℕ) :
    MeasurableSet {ω | nativeAnswer ground complete v query profile ω = true} := by
  let E := queryExperiment ground complete v query profile
  let S := E.own.data.toPhysicalNoiseData
  have hp := (physicalBrownian_adapted_stopping S).1 (reportDeadline : ℝ).toNNReal
  have hm := hp.mono (S.filtration.le _) le_rfl
  have hcoord := (measurable_pi_apply
    (.inr (.inl (viewPort (doneView true))) : PageFamily.Coord (viewCount PaperGlyph + 4))).comp
      (measurable_subtype_coe.comp hm)
  have he : {ω | nativeAnswer ground complete v query profile ω = true} =
      {ω | (1 / 5 : ℝ) ≤
        ((queryExperiment ground complete v query profile).supportHistory ω).x
          reportDeadline (viewPort (doneView true))} := by
    ext ω
    simp [nativeAnswer, answerRead]
  rw [he]
  exact measurableSet_le measurable_const hcoord

theorem native_probability_margins (query profile : ℕ) :
    (evaluate query profile = true → 1 - (1 / 51200 : ℝ) ≤
      ground.μ.real {ω | nativeAnswer ground complete v query profile ω = true}) ∧
    (evaluate query profile = false →
      ground.μ.real {ω | nativeAnswer ground complete v query profile ω = true} ≤ 1 / 51200) := by
  let := ground.probability
  have he := native_query_error ground complete v query profile
  constructor
  · intro ht
    rw [ht] at he
    have hc := probReal_add_probReal_compl (μ := ground.μ)
      (native_answer_measurable ground complete v query profile)
    change ground.μ.real {ω | nativeAnswer ground complete v query profile ω = true}ᶜ ≤
      1 / 51200 at he
    linarith
  · intro hf
    rw [hf] at he
    simpa only [Bool.not_eq_false] using he

def majorityWord (profile : ℕ) (w : Word) (i : Fin 2) : Bool :=
  decide ((1 / 2 : ℝ) ≤ ground.μ.real
    {ω | nativeAnswer ground complete v (2 * wordAddress w + i.val) profile ω = true})

theorem majority_word_matches (profile : Fin 16) (w : Word) (hw : w ∈ binaryBattery 3)
    (i : Fin 2) :
    majorityWord ground complete v profile w i =
      maskRelation (runtimeMasks.getD profile 0) w i := by
  have he := word_program_matches w hw i profile
  obtain ⟨ht, hf⟩ := native_probability_margins ground complete v
    (2 * wordAddress w + i.val) profile
  unfold majorityWord
  cases hb : maskRelation (runtimeMasks.getD profile 0) w i
  · rw [hb] at he
    have hp := hf he
    exact decide_eq_false (by linarith)
  · rw [hb] at he
    have hp := ht he
    exact decide_eq_true (by linarith)

end
end MindFormal.A595Paper
