import MindFormal.Example.A695LearningValue.LargeNoisePair

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory ProbabilityTheory ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

def readHorizon : ℝ≥0 := ⟨settledAt+3000000,by linarith [settledAt_pos]⟩

theorem readHorizon_late : settledAt < (readHorizon:ℝ) := by
  change settledAt < settledAt+3000000
  linarith

theorem sum_at_plateau : |bankSum 1 0 Neutral.pairStart settledAt-10| ≤ 6 := by
  have ha : (Neutral.pairStart:ℝ) ≤ 1 := Neutral.pairStart_bound.trans (by norm_num)
  have hw := abs_le.mp (post_move 1 0 Neutral.pairStart ha (fun _ ↦ rfl) 1 (by decide)
    (show switchTime ≤ settledAt by dsimp [settledAt]; linarith)
    (show settledAt ≤ switchTime+2 from le_rfl) 0)
  have ho := abs_le.mp (post_move 1 0 Neutral.pairStart ha (fun _ ↦ rfl) 1 (by decide)
    (show switchTime ≤ settledAt by dsimp [settledAt]; linarith)
    (show settledAt ≤ switchTime+2 from le_rfl) 1)
  have hs := at_switch 1 0 Neutral.pairStart ha (fun _ ↦ rfl) 1 (by decide)
  have hv := initial_value_window 1 0 Neutral.pairStart ha 0
  rw [hs.1] at hw
  rw [hs.2] at ho
  rw [bankSum,abs_le]
  constructor <;> linarith

theorem tail_at_read : tailError 1 0 Neutral.pairStart readHorizon < 3/100 := by
  have he : Real.exp (-(readHorizon-settledAt)/500000) < (1/100:ℝ) := by
    have hx : -(readHorizon-settledAt)/500000 = (-3:ℝ)+(-3) := by
      change -((settledAt+3000000)-settledAt)/500000 = (-3:ℝ)+(-3)
      ring
    rw [hx,Real.exp_add]
    have h3 := exp_neg_three_lt
    have hp := Real.exp_pos (-3)
    nlinarith
  unfold tailError
  have hb := mul_le_mul_of_nonneg_right sum_at_plateau
    (Real.exp_pos (-(readHorizon-settledAt)/500000)).le
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An explicit finite read works, so the tail and state conditions do
not leave the noisy existence claim conditional on an unbuilt horizon. -/
theorem arbitrarily_small_read (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) {εmax : ℝ} (hmax : 0 < εmax) :
    ∃ eps : ℝ, ∃ heps : 0 < eps, eps < εmax ∧
      ∃ good : Set Ω, MeasurableSet good ∧ 1-2*Neutral.finiteFailure ≤ G.μ.real good ∧
        ∀ ω ∈ good,
          (noiseData eps heps 0 Neutral.pairStart G hG).Good ω ∧
          (noiseData eps heps 1 Neutral.pairStart G hG).Good ω ∧
          (actual eps heps 0 Neutral.pairStart G hG ω).input =
            (actual eps heps 1 Neutral.pairStart G hG ω).input ∧
          ∀ i : Fin 2,
            |actualBank eps heps 0 G hG readHorizon ω i-
              limitBank 1 0 1 Neutral.pairStart i| < 1/10 ∧
            |actualBank eps heps 1 G hG readHorizon ω i-
              limitBank 1 1 0 Neutral.pairStart i| < 1/10 ∧
            47/10 < |actualBank eps heps 0 G hG readHorizon ω i-
              actualBank eps heps 1 G hG readHorizon ω i| := by
  let eps := min εmax (pairAmplitudeLimit readHorizon (1/1000))/2
  have heps : 0 < eps := div_pos
    (lt_min hmax (pairAmplitudeLimit_pos readHorizon (by norm_num))) (by norm_num)
  have hsmall : eps ≤ pairAmplitudeLimit readHorizon (1/1000) := by
    dsimp [eps]
    linarith [min_le_right εmax (pairAmplitudeLimit readHorizon (1/1000)),
      pairAmplitudeLimit_pos readHorizon (by norm_num : (0:ℝ) < 1/1000)]
  refine ⟨eps,heps,?_,finite_pair eps heps readHorizon G hG (by norm_num)
    (by norm_num) readHorizon_late.le (by linarith [tail_at_read]) hsmall⟩
  dsimp [eps]
  linarith [min_le_left εmax (pairAmplitudeLimit readHorizon (1/1000))]

end
end MindFormal.A695LearningValue.Large
