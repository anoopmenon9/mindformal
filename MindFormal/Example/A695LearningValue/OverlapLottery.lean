import MindFormal.Example.A695LearningValue.OverlapPreparation
import MindFormal.Tools.A695LearningValue.FourLottery

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory OverlapSource
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Actual whole-set availability at a=b=trainEnd+readDelay. The first
coordinate chooses a sensory amplitude; every arm uses the same native mind. -/
def overlapLotteryProbability (d : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : ℝ :=
  (fourLottery G.μ).real (fourEvent (fun i ↦ overlapHolding d i G hG 0))

theorem overlap_lottery_estimate (d : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) :
    |overlapLotteryProbability d G hG - (1 - (d.val : ℝ) / 4)| ≤ zeta := by
  let : IsProbabilityMeasure G.μ := G.probability
  exact four_probability_error G.μ _ (fun i ↦ overlap_holding_measurable d i G hG 0) d
    (fun i ↦ overlap_point_probability d i G hG)

theorem overlap_lottery_adjacent (k : Fin 3) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) :
    7 / 32 ≤ overlapLotteryProbability k.castSucc G hG -
      overlapLotteryProbability k.succ G hG := by
  have h1 := abs_le.mp (overlap_lottery_estimate k.castSucc G hG)
  have h2 := abs_le.mp (overlap_lottery_estimate k.succ G hG)
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h1 h2
  norm_num only [zeta] at h1 h2
  linarith [h1.1, h2.2]

/-- The uniform lottery is a product with the original noise law. Its
measurable event retains blank teaching, all moving writers, the cosine
bands, every target copy and the held concurrent set in each arm. -/
theorem overlap_lottery_event (d : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) :
    ∃ good : Set (Fin 4 × Ω), MeasurableSet good ∧
      1 - 4 * 360 * Real.exp (-bN ^ 2 / (2 * noise ^ 2 * Htot)) ≤
        (fourLottery G.μ).real good ∧
      ∀ z ∈ good, TestRealization d z.1 G hG z.2 ∧
        (z.2 ∈ overlapHolding d z.1 G hG 0 ↔ d.val ≤ z.1.val) ∧
        (0 < d.val → z.2 ∈ overlapHolding d z.1 G hG (d.castLE (by decide : 4 ≤ 9))) := by
  let : IsProbabilityMeasure G.μ := G.probability
  choose good hm hp hr using (fun i ↦ overlap_native_event d i G hG)
  refine ⟨fourEvent good, fourEvent_measurable good hm, ?_, ?_⟩
  · rw [fourEvent_probability G.μ good hm]
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hp i)
    have hcount : (∑ _i : Fin 4,
        (1 - 4 * 360 * Real.exp (-bN ^ 2 / (2 * noise ^ 2 * Htot)))) =
        4 * (1 - 4 * 360 * Real.exp (-bN ^ 2 / (2 * noise ^ 2 * Htot))) := by simp; ring
    rw [hcount] at hh
    linarith
  · intro z hz
    exact hr z.1 z.2 ((fourEvent_mem good z).mp hz)

theorem overlap_lottery_positive (d : Fin 4) (G : EquationGround Ω Sources)
    (hG : CompletedEquationGround G) : 0 < overlapLotteryProbability d G hG := by
  have hh := (abs_le.mp (overlap_lottery_estimate d G hG)).1
  have hd : (d.val : ℝ) ≤ 3 := by exact_mod_cast (show d.val ≤ 3 from by omega)
  norm_num only [zeta] at hh
  linarith

end
end MindFormal.A695LearningValue
