import MindFormal.Chapters.Ch16.CalibratedQueries
import MindFormal.Chapters.Ch13.ProspectRouting
set_option linter.style.header false

namespace MindFormal.MarketLearning
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal ENNReal

def singleAccount (Ap Am pool Q : ℝ) : ℝ := Q * (5 * Ap - 4 * Am) / (6 * pool)
def groupedAccount (Ap Am pool Q : ℝ) : ℝ := Q * (25 * Ap - 16 * Am) / (18 * pool)

/-- The faithful one - round and independent three - round monetary codes give
exactly the two reference scores and the per - round difference in IL16.2. -/
theorem lottery_accounts (Ap Am pool Q : ℝ) :
    (1 / 3 : ℝ) * (Ap * (5 * Q / 2) / pool) - (2 / 3 : ℝ) * (Am * Q / pool) =
      singleAccount Ap Am pool Q ∧
    (12 / 27 : ℝ) * (Ap * (Q / 2) / pool) + (6 / 27 : ℝ) * (Ap * (4 * Q) / pool) +
      (1 / 27 : ℝ) * (Ap * (15 * Q / 2) / pool) - (8 / 27 : ℝ) * (Am * (3 * Q) / pool) =
        groupedAccount Ap Am pool Q ∧
    groupedAccount Ap Am pool Q / 3 - singleAccount Ap Am pool Q =
      10 * Q * (Am - Ap) / (27 * pool) := by
  dsimp [singleAccount, groupedAccount]
  constructor
  · ring
  constructor <;> ring

/-- The stipulated calibration puts the two account slopes on opposite
sides of zero; equal slopes remove this route's per - round difference. -/
theorem lottery_account_slopes {Ap Am pool : ℝ} (hA : 0 < Ap) (hP : 0 < pool)
    (ratio : (5 / 4 : ℝ) < Am / Ap ∧ Am / Ap < (25 / 16 : ℝ)) :
    StrictAnti (singleAccount Ap Am pool) ∧ StrictMono (groupedAccount Ap Am pool) := by
  have hlo := (lt_div_iff₀ hA).mp ratio.1
  have hhi := (div_lt_iff₀ hA).mp ratio.2
  have hsingle : (5 * Ap - 4 * Am) / (6 * pool) < 0 := div_neg_of_neg_of_pos (by linarith) (by
    positivity)
  have hgroup : 0 < (25 * Ap - 16 * Am) / (18 * pool) := div_pos (by linarith) (by positivity)
  constructor
  · intro x y hxy
    simpa only [singleAccount, mul_div_assoc] using mul_lt_mul_of_neg_right hxy hsingle
  · intro x y hxy
    simpa only [groupedAccount, mul_div_assoc] using mul_lt_mul_of_pos_right hxy hgroup

/-- The exact expected - sign step: the good event has the full - endowment
difference and every exceptional path is charged its worst negative amount. -/
theorem mean_bet_increase {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω)
    [IsProbabilityMeasure mu] (difference : Ω → ℝ) (good : Set Ω) (hgood : MeasurableSet good)
    {W epsilon : ℝ} (hW : 0 < W) (he : epsilon < 1 / 2)
    (hmass : 1 - epsilon ≤ mu.real good) (hi : Integrable difference mu)
    (on : ∀ z ∈ good, difference z = W) (off : ∀ z, -W ≤ difference z) :
    W * (1 - 2 * epsilon) ≤ ∫ z, difference z ∂mu ∧ 0 < ∫ z, difference z ∂mu := by
  let lower := good.indicator (fun _ ↦ W) + goodᶜ.indicator (fun _ ↦ -W)
  have hg : Integrable (good.indicator (fun _ : Ω ↦ W)) mu :=
    integrable_const W |>.indicator hgood
  have hc : Integrable (goodᶜ.indicator (fun _ : Ω ↦ -W)) mu :=
    integrable_const (-W) |>.indicator hgood.compl
  have hl : (∫ z, lower z ∂mu) ≤ ∫ z, difference z ∂mu := by
    apply integral_mono (hg.add hc) hi
    intro z
    by_cases hz : z ∈ good
    · simp [hz, on z hz]
    · simpa [lower, hz] using off z
  have hind : (∫ z, lower z ∂mu) = W * (2 * mu.real good - 1) := by
    change (∫ z, good.indicator (fun _ ↦ W) z + goodᶜ.indicator (fun _ ↦ -W) z ∂mu) = _
    rw [integral_add hg hc]
    rw [integral_indicator_const W hgood, integral_indicator_const (-W) hgood.compl]
    have hcomp := probReal_add_probReal_compl (μ := mu) hgood
    rw [show mu.real goodᶜ = 1 - mu.real good by linarith]
    change mu.real good * W + (1 - mu.real good) * (-W) = _
    ring
  rw [hind] at hl
  constructor
  · nlinarith
  · nlinarith [mul_pos hW (by linarith : 0 < 1 - 2 * epsilon)]

end
end MindFormal.MarketLearning
