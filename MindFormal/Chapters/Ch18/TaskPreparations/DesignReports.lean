import MindFormal.Example.TaskPreparations.DesignRun
import MindFormal.Example.TaskPreparations.DesignMargins
import MindFormal.Chapters.Ch18.TaskPreparations.DesignInstrument
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! MT18.5's emitted strings and scores are read from the retained native record. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω (Coord 10)) (hG : CompletedEquationGround G)

theorem design_first_probability (bar : ℚ) (w : Fin 10)
    (hw : w = 4 ∨ w = 5 ∨ w = 6) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 10)
    (hq : (bar : ℝ) + 1 / 1000000 < designRef (1 / 10) (1 / 10) u w)
    (hr : ∀ t ∈ Icc (0 : ℝ) u, ∀ j : Fin 10, j ≠ w → (j = 4 ∨ j = 5 ∨ j = 6) →
      designRef (1 / 10) (1 / 10) t j < (bar : ℝ) - 1 / 1000000) :
    let E := designExperiment bar (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
    1 - fullFailure 10 ≤ G.μ.real {ω | (E.supportRecord 10 false 0 ω).2 = Sum.inl w} := by
  let := G.probability
  let E := designExperiment bar (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
  obtain ⟨good, _, hp, hc⟩ := design_event bar (1 / 10) (1 / 10)
    (by norm_num) (by norm_num) G hG
  apply hp.trans (measureReal_mono (μ := G.μ) ?_)
  intro ω hω
  have hbar : E.mind.reads.actionBar = (bar : ℝ) := rfl
  have hout : E.mind.reads.outputs w = true := by
    rcases hw with rfl | rfl | rfl <;> rfl
  obtain ⟨t, _, ht⟩ := first_act_by_margins E ω 10 u hu w (designRef (1 / 10) (1 / 10))
    hout (fun t ht ↦ ((hc ω hω).2 t ⟨ht.1, ht.2.trans hu.2⟩).2)
    (by rw [hbar]; exact hq)
    (by
      intro t ht j hj ho
      rw [hbar]
      apply hr t ht j hj
      change (j == 4 || j == 5 || j == 6) = true at ho
      simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using ho)
  exact congrArg Prod.snd ht

theorem design_high :
    let E := designExperiment (4 / 25) (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
    1 - fullFailure 10 ≤ G.μ.real {ω | (E.supportRecord 10 false 0 ω).2 = Sum.inl 6} ∧
    1 - fullFailure 10 ≤
      ∫ ω, designScore (FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω)) ∂G.μ := by
  let E := designExperiment (4 / 25) (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
  have hp := design_first_probability G hG (4 / 25) 6 (by simp) 10 (by norm_num)
    (by convert design_high_margins.1 using 1 ; norm_num)
    (by
      intro t ht j hj ho
      have hcases : j = 4 ∨ j = 5 := by
        rcases ho with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact False.elim (hj h)
      convert design_high_margins.2 t ht j hcases using 1 ; norm_num)
  refine ⟨hp, ?_⟩
  change 1 - fullFailure 10 ≤ ∫ ω,
    designScore (FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω)) ∂E.ground.μ
  rw [design_expected_score E 10]
  exact hp

theorem design_low :
    let E := designExperiment (1 / 10) (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
    1 - fullFailure 10 ≤ G.μ.real {ω | (E.supportRecord 10 false 0 ω).2 = Sum.inl 4} ∧
    (∫ ω, designScore (FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω)) ∂G.μ) ≤
      fullFailure 10 := by
  let E := designExperiment (1 / 10) (1 / 10) (1 / 10) (by norm_num) (by norm_num) G hG
  have hp := design_first_probability G hG (1 / 10) 4 (by simp) 1 (by norm_num)
    (by convert design_low_margins.1 using 1 ; norm_num)
    (by
      intro t ht j hj ho
      have hcases : j = 5 ∨ j = 6 := ho.resolve_left hj
      convert design_low_margins.2 t ht j hcases using 1 ; norm_num)
  refine ⟨hp, ?_⟩
  change (∫ ω, designScore (FourReads.firstMark (fun k ↦ E.supportRecord 10 false k ω))
    ∂E.ground.μ) ≤ fullFailure 10
  rw [design_expected_score E 10]
  exact rival_probability E 10 0 4 6 (by decide) (fullFailure 10) hp

theorem design_feature_deleted (f g : ℝ)
    (hf : f ∈ Icc (0 : ℝ) (1 / 10)) (hg : g ∈ Icc (0 : ℝ) (1 / 10))
    (hfg : f + g = 1 / 10) :
    let E := designExperiment (4 / 25) f g hf hg G hG
    1 - fullFailure 10 ≤ G.μ.real {ω | ∀ t ∈ Icc (0 : ℝ) 10,
      (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) 6 <
        E.mind.reads.actionBar} := by
  let := G.probability
  let E := designExperiment (4 / 25) f g hf hg G hG
  obtain ⟨good, _, hp, hc⟩ := design_event (4 / 25) f g hf hg G hG
  apply hp.trans (measureReal_mono (μ := G.μ) ?_)
  intro ω hω t ht
  have hh := (abs_lt.mp (((hc ω hω).2 t ht).2 6)).2
  have hm := design_deleted_margin hfg ht.1
  have hbar : E.mind.reads.actionBar = (16 / 100 : ℝ) := by
    norm_num [E, designExperiment, experiment, mind, RationalMind.toInstance, designData, data]
  rw [hbar]
  linarith

end
end MindFormal.TaskPreparations
