import MindFormal.Chapters.Ch18.TaskPreparations.CheckingUtility
import MindFormal.Chapters.Ch18.TaskPreparations.ReadAlgebra
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The eight MT18.3 tests, on the independently fixed arithmetic bits and
the unique maximizer of the verified delivered-utility menu. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
variable (G : EquationGround Ω (Coord 8)) (hG : CompletedEquationGround G)

def quietChecking (strength : ℚ) : StateExperiment Ω 8 2 Unit Unit (Coord 8) :=
  checkingExperiment strength G hG (fun _ ↦ 1 / 10) (fun _ ↦ by norm_num) measurable_const

theorem checking_test_consequences (E : StateExperiment Ω 8 2 Unit Unit (Coord 8))
    (hp : 1 - fullFailure 8 ≤ E.ground.μ.real {ω |
      FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4} ∧
      E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ≤
        fullFailure 8 ∧
      1 - fullFailure 8 ≤ E.ground.μ.real {ω | (E.supportRecord 10 false 0 ω).2 = Sum.inl 4}) :
    (1 / 2 < E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4} ∧
      E.ground.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ≤ 1 / 2) ∧
      FourReads.MajorityUtility E 10 4 := by
  have hQ := fullFailure_small (show 8 ≤ 10 by norm_num)
  refine ⟨⟨by linarith [hp.1], by linarith [hp.2.1]⟩, ?_⟩
  unfold FourReads.MajorityUtility
  rw [first_law_record]
  linarith [hp.2.2]

theorem quiet_checking_tests (strength : ℚ)
    (hs : (strength : ℝ) ∈ Icc (0 : ℝ) (3 / 2))
    (hγ : 21 / 200 ≤ (strength : ℝ) * (1 / 10)) :
    let E := quietChecking G hG strength
    (1 / 2 < G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4} ∧
      G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ≤ 1 / 2) ∧
      FourReads.MajorityUtility E 10 4 := by
  exact checking_test_consequences (quietChecking G hG strength)
    (checking_correct_probabilities strength G hG (fun _ ↦ 1 / 10)
      (fun _ ↦ by norm_num) measurable_const hs (Filter.Eventually.of_forall (fun _ ↦ hγ)))

theorem strong_quiet_tests :
    let E := quietChecking G hG (3 / 2)
    (1 / 2 < G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4} ∧
      G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ≤ 1 / 2) ∧
      FourReads.MajorityUtility E 10 4 :=
  quiet_checking_tests G hG (3 / 2) (by norm_num) (by norm_num)

theorem weak_quiet_tests :
    let E := quietChecking G hG (21 / 20)
    (1 / 2 < G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4} ∧
      G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ≤ 1 / 2) ∧
      FourReads.MajorityUtility E 10 4 :=
  quiet_checking_tests G hG (21 / 20) (by norm_num) (by norm_num)

variable (χ : Ω → ℝ) (hχ : ∀ ω, χ ω ∈ Icc (0 : ℝ) (1 / 7))
  (hF0 : Measurable[G.filtration 0] χ)

theorem strong_uncertain_tests (hlaw : HasLaw χ uncertainLaw G.μ) :
    let E := checkingExperiment (3 / 2) G hG χ hχ hF0
    (1 / 2 < G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4} ∧
      G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ≤ 1 / 2) ∧
      FourReads.MajorityUtility E 10 4 := by
  apply checking_test_consequences (checkingExperiment (3 / 2) G hG χ hχ hF0)
  apply checking_correct_probabilities (3 / 2) G hG χ hχ hF0 (by norm_num)
  filter_upwards [uncertain_support hlaw] with ω hω
  rcases hω with h | h <;> rw [h] <;> norm_num

theorem weak_uncertain_failures (hlaw : HasLaw χ uncertainLaw G.μ) :
    let E := checkingExperiment (21 / 20) G hG χ hχ hF0
    ¬ (1 / 2 < G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 4} ∧
      G.μ.real {ω | FourReads.awareness (E.supportHistory ω).x (12 / 100) 10 3} ≤ 1 / 2) ∧
      ¬ FourReads.MajorityUtility E 10 4 := by
  let E := checkingExperiment (21 / 20) G hG χ hχ hF0
  have hp := checking_weak_uncertain G hG χ hχ hF0 hlaw
  have hQ := fullFailure_small (show 8 ≤ 10 by norm_num)
  constructor
  · rintro ⟨_, hf⟩
    linarith [hp.1]
  · have hw : 1 - (1 / 4 + fullFailure 8) ≤
        E.ground.μ.real {ω | (E.supportRecord 10 false 0 ω).2 = Sum.inl 3} := by
      change 1 - (1 / 4 + fullFailure 8) ≤
        G.μ.real {ω | (E.supportRecord 10 false 0 ω).2 = Sum.inl 3}
      linarith [hp.2]
    have hr := rival_probability E 10 0 3 4 (by decide) (1 / 4 + fullFailure 8) hw
    unfold FourReads.MajorityUtility
    rw [first_law_record]
    linarith

end
end MindFormal.TaskPreparations
