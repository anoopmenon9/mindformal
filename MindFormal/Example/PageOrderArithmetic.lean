import MindFormal.Example.PageOrder
set_option linter.style.header false

/-! Checked positive constants and separated read margins for the order pair. -/
namespace MindFormal.PageOrder
noncomputable section
open PageFamily
open scoped NNReal

local notation "P" => parameters

theorem acquisition_numbers : 0 ≤ error ∧ error < 5 / 10 ^ 14 ∧
    roleDoseBound P 1 1 trainEnd + error < relationCap ∧
    1 - (P).activity.g + 2 * noiseLevel < (1 : ℝ) := by
  norm_num [error, roleLinkError, roleActivityError, roleTargetError, roleRawError, roleLoss,
    roleDoseBound, parameters, PageRole.parameters, relationCap, noiseLevel, trainEnd]

theorem query_numbers : 0 ≤ queryChange ∧ queryChange < 2021 / 10 ^ 15 ∧
    relationCap + queryChange < queryCap ∧ 0 < roleCueTarget P 1 queryCap ∧
    queryError < learnedDose := by
  norm_num [queryChange, roleQueryChange, roleQueryRate, roleLoss, queryError, error,
    roleLinkError, roleActivityError, roleTargetError, roleRawError, roleCueTarget,
    learnedDose, parameters, PageRole.parameters, relationCap, queryCap, noiseLevel,
    queryLength, trainEnd]

theorem blank_number {t : ℝ} (ht : 9 / 100 ≤ t) :
    roleBlankBound P 1 relationCap (2 * noiseLevel) t < 1 / 10 ^ 13 := by
  have he : Real.exp (-((P).activity.ν * (1 - 2 * relationCap / (P).activity.σ) * t)) <
      1 / 10 ^ 30 := by
    apply PageRole.exp_large
    norm_num [parameters, PageRole.parameters, relationCap]
    linarith
  have he' : Real.exp (-(P).activity.ν * (1 - 2 * relationCap / (P).activity.σ) * t) <
      1 / 10 ^ 30 := by convert he using 2; ring
  unfold roleBlankBound
  norm_num [parameters, PageRole.parameters, relationCap, noiseLevel] at he' ⊢
  linarith

theorem read_numbers : Real.log 2 / (P).activity.ν < (queryLength : ℝ) ∧
    (P).action < roleRightScore P 1 queryCap learnedDose queryError (2 * noiseLevel) queryLength ∧
    (1 / 10 ^ 13 + (queryError + 5 * (P).a + 8 * noiseLevel) / (1 - queryCap) +
      2 * (P).a < (P).action) := by
  have he : Real.exp (-(P).activity.ν *
      ((queryLength : ℝ) - Real.log 2 / (P).activity.ν)) < 1 / 10 ^ 30 := by
    rw [neg_mul]
    apply PageRole.exp_large
    norm_num [parameters, PageRole.parameters, queryLength]
    linarith [PageRole.log_two_lt_one]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [parameters, PageRole.parameters, queryLength]
    linarith [PageRole.log_two_lt_one]
  · unfold roleRightScore
    have hr : 5 / 10 ^ 11 <
        roleRightTarget P 1 queryCap learnedDose queryError (2 * noiseLevel) := by
      norm_num [roleRightTarget, roleCueActivity, roleCueTarget, queryError, error, queryChange,
        roleLinkError, roleActivityError, roleTargetError, roleRawError, roleLoss,
        roleQueryChange, roleQueryRate, learnedDose, parameters, PageRole.parameters,
        relationCap, queryCap, noiseLevel, queryLength, trainEnd]
    have hh := mul_lt_mul_of_pos_right hr (show 0 < 1 - Real.exp (-(P).activity.ν *
        ((queryLength : ℝ) - Real.log 2 / (P).activity.ν)) by linarith)
    norm_num [parameters, PageRole.parameters, noiseLevel] at hh he ⊢
    linarith
  · norm_num [queryError, error, queryChange, roleLinkError, roleActivityError, roleTargetError,
      roleRawError, roleLoss, roleQueryChange, roleQueryRate, learnedDose, parameters,
      PageRole.parameters, relationCap, queryCap, noiseLevel, queryLength, trainEnd]

end
end MindFormal.PageOrder
