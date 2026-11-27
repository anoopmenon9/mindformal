import MindFormal.Example.A695LearningValue.OverlapLottery
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Section 5--6's finite, noisy endpoint read (a=b=t), on one completed
18-content/360-source member. The amplitude is independently uniform. No
finite-time, acquired-bank, profile, winner or probability premise is supplied.
The event contains the actual original run, both writers, learned similarities
and simultaneous holding of the concurrent set. -/
@[clause "05.10" 3]
theorem result_05_10_3_L698 (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    (∀ d, |overlapLotteryProbability d G hG - (1 - (d.val : ℝ) / 4)| ≤ zeta) ∧
    (∀ k : Fin 3, 7 / 32 ≤ overlapLotteryProbability k.castSucc G hG -
      overlapLotteryProbability k.succ G hG) ∧
    (∀ d, (fourLottery G.μ).real (fourEvent (fourPrepared (Ω := Ω) d)) =
      1 - (d.val : ℝ) / 4) ∧
    (∀ d, ∃ good : Set (Fin 4 × Ω), MeasurableSet good ∧
      1 - 4 * 360 * Real.exp (-bN ^ 2 / (2 * noise ^ 2 * Htot)) ≤
        (fourLottery G.μ).real good ∧
      ∀ z ∈ good, TestRealization d z.1 G hG z.2 ∧
        (z.2 ∈ overlapHolding d z.1 G hG 0 ↔ d.val ≤ z.1.val) ∧
        (0 < d.val → z.2 ∈ overlapHolding d z.1 G hG (d.castLE (by decide : 4 ≤ 9)))) ∧
    (∀ᵐ ω ∂G.μ, ∀ d i : Fin 4, ∀ t ∈ Icc (0 : ℝ) (trainEnd mainBank),
      (testRun d i G hG ω).state t = (testRun 0 0 G hG ω).state t) := by
  let : IsProbabilityMeasure G.μ := G.probability
  exact ⟨fun d ↦ overlap_lottery_estimate d G hG,
    fun k ↦ overlap_lottery_adjacent k G hG, fourPrepared_probability G.μ,
    fun d ↦ overlap_lottery_event d G hG, overlap_all_preparations_common G hG⟩

/-- Section 6's nonempty regime is acquired from the zero state with the
same positive gain/noise and full II/III/D4 throughout. Taught is proved on
the original event, never an entering-state assumption. Every comparison
has positive actual target-set holding probability. -/
@[clause "05.10" 4]
theorem result_05_10_4_L698 (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    0 < a ∧ 0 < m ∧ 0 < noise ∧
    4 * 360 * Real.exp (-bN ^ 2 / (2 * noise ^ 2 * Htot)) = zeta ∧
    (∀ d, 0 < overlapLotteryProbability d G hG) ∧
    (∀ d i, ∃ good : Set Ω, MeasurableSet good ∧ 1 - zeta / 2 ≤ G.μ.real good ∧
      ∀ ω ∈ good, TestRealization d i G hG ω) ∧
    (∀ᵐ ω ∂G.μ, ∀ d i : Fin 4, ∀ t ∈ Icc (0 : ℝ) (trainEnd mainBank),
      (testRun d i G hG ω).state t = (testRun 0 0 G hG ω).state t) := by
  exact ⟨a_pos, m_pos, noise_pos, printed_noise_bill,
    fun d ↦ overlap_lottery_positive d G hG, fun d i ↦ test_event d i G hG,
    overlap_all_preparations_common G hG⟩

end
end MindFormal.A695LearningValue
