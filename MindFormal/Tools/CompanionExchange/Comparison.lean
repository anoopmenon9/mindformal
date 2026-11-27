import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set

def epsilon : ℝ := 1 / 10 ^ 12
def noiseBudget : ℝ := 1 / 10 ^ 6
def activityError : ℝ := 630 * epsilon + 22 * noiseBudget
def valueError : ℝ := 340 * activityError + 2 * noiseBudget

/-- The two rates in the source comparison remain distinct. -/
def rewardValue (K t : ℝ) : ℝ :=
  5 / 2 * K + (2 - 5 / 2 * K) * Real.exp (-(4 / 25) * t)

def costValue (t : ℝ) : ℝ := 1 / 40 * (1 - Real.exp (-(8 / 25) * t))

def referenceGap (K : ℝ) : ℝ := rewardValue K 10 - costValue 10 - 1

def rewardSlope : ℝ := 5 / 2 * (1 - Real.exp (-(8 / 5 : ℝ)))

def rewardThreshold : ℝ :=
  (1 - 2 * Real.exp (-(8 / 5 : ℝ)) +
    1 / 40 * (1 - Real.exp (-(16 / 5 : ℝ)))) / rewardSlope

def signAllowance : ℝ := 4 * valueError / rewardSlope

theorem errors_positive : 0 < activityError ∧ 0 < valueError := by
  norm_num [activityError, valueError, epsilon, noiseBudget]

theorem error_numbers :
    activityError < 23 / 10 ^ 6 ∧ valueError < 7483 / 10 ^ 6 ∧
      4 * valueError < 29932 / 10 ^ 6 := by
  norm_num [activityError, valueError, epsilon, noiseBudget]

theorem rewardSlope_pos : 0 < rewardSlope := by
  unfold rewardSlope
  have h : Real.exp (-(8 / 5 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  positivity

theorem referenceGap_affine (K : ℝ) :
    referenceGap K = rewardSlope * (K - rewardThreshold) := by
  have h : rewardSlope * rewardThreshold =
      1 - 2 * Real.exp (-(8 / 5 : ℝ)) +
        1 / 40 * (1 - Real.exp (-(16 / 5 : ℝ))) := by
    unfold rewardThreshold
    field_simp [ne_of_gt rewardSlope_pos]
  rw [mul_sub, h]
  unfold referenceGap rewardValue costValue rewardSlope
  norm_num only
  ring

/-- W2.5, with the entire contrast allowance and neither rounded endpoint.
An enclosure yields no sign conclusion inside the closed allowance band. -/
theorem approval_sign_intervals (K actual : ℝ)
    (enclosure : |actual - referenceGap K| ≤ 4 * valueError) :
    (rewardThreshold + signAllowance < K → 0 < actual) ∧
      (K < rewardThreshold - signAllowance → actual < 0) ∧
      (rewardThreshold - signAllowance ≤ K ∧ K ≤ rewardThreshold + signAllowance →
        |actual| ≤ rewardSlope * |K - rewardThreshold| + 4 * valueError) := by
  have hp := rewardSlope_pos
  have ha := abs_le.mp enclosure
  rw [referenceGap_affine] at ha
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he : rewardSlope * signAllowance = 4 * valueError := by
      unfold signAllowance
      field_simp
    nlinarith [mul_lt_mul_of_pos_left h hp]
  · intro h
    have he : rewardSlope * signAllowance = 4 * valueError := by
      unfold signAllowance
      field_simp
    nlinarith [mul_lt_mul_of_pos_left h hp]
  · intro _
    calc
      |actual| ≤ |actual - referenceGap K| + |referenceGap K| := by
        calc
          |actual| = |actual - referenceGap K + referenceGap K| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      _ ≤ 4 * valueError + |referenceGap K| := by gcongr
      _ = _ := by rw [referenceGap_affine, abs_mul, abs_of_pos hp]; ring

end
end MindFormal.CompanionExchange
