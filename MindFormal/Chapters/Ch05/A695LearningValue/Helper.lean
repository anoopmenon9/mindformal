import MindFormal.Example.A695LearningValue.HelperProbability
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The acquired helper is the source's W_(T,D0)=4, lifted to FOUR
entries of weight two. The two-unit cue and five-unit retention read
continue the same original learner, including II, III, D4 and its native
records. No bank, target margin, winner or probability is supplied. -/
@[clause "05.10" 5]
theorem result_05_10_5_L698 (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    (∀ a b : Fin 2, helperBank.matrix (named 0 a) (named 1 b) = 2) ∧
    0 < noise ∧ 0 < m ∧
    (∀ b : Fin 2, 2 * (helperReference false).path helperRead (named 0 b) < 7 / 1000) ∧
    (∀ b : Fin 2, 21 / 100 < 2 * (helperReference true).path helperRead (named 0 b)) ∧
    (∃ t ∈ Ioo (0 : ℝ) 2, 2 * helperPostFlow true t 2 = 1 / 5) ∧
    (∀ t ∈ Icc (2 : ℝ) (H - (helperCut : ℝ)), ∀ b : Fin 2,
      79 / 350 ≤ 2 * heldTarget helperBank (helperRetention true) (helperPostFlow true t) (named 0 b)) ∧
    (∀ dual, ∃ good : Set Ω, MeasurableSet good ∧ 1 - zeta ≤ G.μ.real good ∧
      ∀ ω ∈ good, HelperRealization dual G hG ω ∧
        (∀ b : Fin 2, 9 / 100 < mindActivity
          ((helperRun dual G hG ω).state (trainEnd helperBank + 2)) (named 0 b)) ∧
        (ω ∈ helperHolding dual G hG 0 ↔ dual = true) ∧
        (dual = true → ω ∈ helperHolding dual G hG 1)) ∧
    (G.μ.real (helperHolding false G hG 0) ≤ zeta ∧
      1 - zeta ≤ G.μ.real (helperHolding true G hG 0) ∧
      1 - zeta ≤ G.μ.real (helperHolding true G hG 0 ∩ helperHolding true G hG 1)) ∧
    (∃ good : Set Ω, MeasurableSet good ∧ 1 - 2 * zeta ≤ G.μ.real good ∧
      ∀ ω ∈ good, HelperRealization false G hG ω ∧ HelperRealization true G hG ω ∧
        ω ∉ helperHolding false G hG 0 ∧
        ω ∈ helperHolding true G hG 0 ∧ ω ∈ helperHolding true G hG 1) ∧
    (∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) (trainEnd helperBank),
      (helperRun false G hG ω).state t = (helperRun true G hG ω).state t) := by
  have hn (b : Fin 2) : (named 0 b).val < 2 := by have hb := b.isLt; dsimp [named]; omega
  refine ⟨helper_bank_lift, noise_pos, m_pos, ?_, ?_, ?_, ?_, ?_,
    helper_probabilities G hG, helper_joint_improvement G hG, helper_preparation_common G hG⟩
  · intro b
    rw [helper_read_reference]
    linarith [helper_alone_read (named 0 b) (hn b)]
  · intro b
    rw [helper_read_reference]
    linarith [helper_dual_read (named 0 b) (hn b)]
  · obtain ⟨t, ht, he⟩ := helper_reaches_before_two
    exact ⟨t, ht, by rw [he]; norm_num⟩
  · intro t ht b
    linarith [helper_T_target_after_two (named 0 b) (hn b) ht]
  · intro dual
    obtain ⟨good, hm, hp, hr⟩ := helper_event dual G hG
    exact ⟨good, hm, hp, fun ω hω ↦ ⟨hr ω hω, helper_actual_verdict dual G hG (hr ω hω)⟩⟩

end
end MindFormal.A695LearningValue
