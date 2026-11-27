import MindFormal.Chapters.Ch11.A630PaperPrograms.BooleanNative
import MindFormal.Chapters.Ch11.A630PaperPrograms.NoiseCertificate

set_option linter.style.header false
set_option maxRecDepth 10000

namespace MindFormal.A630PaperPrograms
noncomputable section
open Set MeasureTheory A595Paper
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

theorem variable_noise_test (σ : ℝ) (hσ : 0 < σ)
    (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values) (test : Test) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - (reportDeadline test : ℝ) * ordinarySumPrice (viewCount ProgramGlyph + 4)
        (Logic.L82.Paper.preparedRowRadius (viewCount ProgramGlyph)) σ ≤ ground.μ.real good ∧
      ∀ ω ∈ good, NativeTest test
        ((NoiseChoice.paperExperiment σ hσ ground complete (primitiveCap test) v
          (programPaper test) programStart programTable).supportHistory ω) := by
  have hH : (reportDeadline test : ℝ≥0) + 1 ≤ (primitiveCap test : ℝ≥0) := by
    exact_mod_cast (deadline_plus_one test).le
  obtain ⟨good, hm, hp, hg⟩ := NoiseChoice.native_local_event σ hσ ground complete
    (primitiveCap test) v (programPaper test) programStart programTable (reportDeadline test) hH
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω
  obtain ⟨acts, reads, paper⟩ := hg ω hω
  refine ⟨acts, paper, final_report_read test _
    (reads (reportDeadline test - 1) (Nat.sub_lt (reportDeadline_pos test) (by decide))), ?_⟩
  intro r hr
  rw [show actualPaper test _ (reportDeadline test) = _ from paper _ le_rfl]
  exact final_bank test r hr

theorem deadline_max (test : Test) : reportDeadline test ≤ primitiveCap .mt := by
  cases test <;> decide +kernel

/-- 25.13.3, CR11.3. P: the unpruned native generation/check/accumulate/
report programs and their literal unary layouts. H: any positive requested
finite three-test battery allowance and complete original-ground continuation.
C: the exact four resource columns, including the three six-gate counter
advances, and one positive amplitude chosen once for all three tests give
a constructed complete native battery event of probability at least 1-epsilon.
The same chosen mind, repertoire, sensory intensity and coefficients serve
all tests and horizons; later larger jobs retain its actual per-operation
allowance. This is no claim of arbitrary accuracy for one already fixed
positive-noise mind. Entry or physical paper errors require the separate
complete conditional bill, and are not set to zero by exact Boolean data. -/
theorem finite_boolean_battery (ε : ℝ) (hε : 0 < ε) :
    ((gateCount .mp, registerCount .mp, tapeSpan .mp, primitiveCap .mp) =
      (65, 67, 18353, 248552556919732802) ∧
    (gateCount .mt, registerCount .mt, tapeSpan .mt, primitiveCap .mt) =
      (73, 75, 22945, 543667637094120002) ∧
    (gateCount .control, registerCount .control, tapeSpan .control, primitiveCap .control) =
      (69, 71, 20585, 371642612576385602)) ∧
    ∃ σ : ℝ, ∃ hσ : 0 < σ,
      ∀ (ground : EquationGround Ω (PageFamily.Coord (viewCount ProgramGlyph + 4)))
        (complete : CompletedEquationGround ground)
        (v : Fin (viewCount ProgramGlyph + 4) → PageFamily.Values),
      ∃ good : Set Ω, MeasurableSet good ∧ 1 - ε ≤ ground.μ.real good ∧
        ∀ ω ∈ good, ∀ test,
          NativeTest test
            ((NoiseChoice.paperExperiment σ hσ ground complete (primitiveCap test) v
              (programPaper test) programStart programTable).supportHistory ω) := by
  have hcap : (0 : ℝ) < primitiveCap .mt := by
    exact_mod_cast lt_trans (by decide : 0 < 2) (cap_positive .mt)
  obtain ⟨σ, hσ, hprice⟩ := NoiseChoice.noise_choice (viewCount ProgramGlyph)
    (ε / (3 * primitiveCap .mt)) (by positivity)
  refine ⟨resource_table, σ, hσ, ?_⟩
  intro ground complete v
  let := ground.probability
  choose events hm hp hg using variable_noise_test σ hσ ground complete v
  let price := ordinarySumPrice (viewCount ProgramGlyph + 4)
    (Logic.L82.Paper.preparedRowRadius (viewCount ProgramGlyph)) σ
  have hb (test : Test) : ground.μ.real (events test)ᶜ ≤
      (reportDeadline test : ℝ) * price := by
    have hc := probReal_add_probReal_compl (μ := ground.μ) (hm test)
    linarith [hp test]
  obtain ⟨good, hgood, _, hcert, hprob⟩ := finite_certificate_event ground.μ
    univ MeasurableSet.univ (ε := 0) (by simp)
    (fun test : Test ↦ (events test)ᶜ)
    (fun test ↦ (reportDeadline test : ℝ) * price) hb
    (Filter.Eventually.of_forall fun _ ↦ True.intro)
  have hprice₀ : 0 ≤ price := by dsimp [price, ordinarySumPrice]; positivity
  have hsum : (∑ test : Test, (reportDeadline test : ℝ) * price) ≤ ε := by
    calc
      _ ≤ ∑ _test : Test, (primitiveCap .mt : ℝ) * price := Finset.sum_le_sum fun test _ ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast deadline_max test) hprice₀
      _ = 3 * (primitiveCap .mt : ℝ) * price := by
        simp only [Finset.sum_const, Finset.card_univ,
          show Fintype.card Test = 3 by decide +kernel, nsmul_eq_mul]
        ring
      _ ≤ ε := by
        have hb' := mul_le_mul_of_nonneg_left hprice.le (by positivity : 0 ≤ 3 *
          (primitiveCap .mt : ℝ))
        have he : 3 * (primitiveCap .mt : ℝ) * (ε / (3 * primitiveCap .mt)) = ε := by
          field_simp
        exact hb'.trans_eq he
  refine ⟨good, hgood, ?_, fun ω hω test ↦
    hg test ω (by simpa using (hcert ω hω).2 test)⟩
  have hmin := (min_le_right 1 (∑ test : Test, (reportDeadline test : ℝ) * price)).trans hsum
  simp only [zero_add] at hprob
  exact (sub_le_sub_left hmin 1).trans hprob

end
end MindFormal.A630PaperPrograms
