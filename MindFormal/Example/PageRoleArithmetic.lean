import MindFormal.Example.PageRole
import MindFormal.Example.PageBankArithmetic
set_option linter.style.header false

/-! Exact bounds for the eleven-content role mind. -/
namespace MindFormal.PageRole
noncomputable section
open PageFamily
open scoped NNReal

theorem exp_large {x : ℝ} (hx : 100 ≤ x) :
    Real.exp (-x) < 1 / 10 ^ 30 := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-20)).le
    PageBank.exp_neg_twenty_bound.le 5
  have he : Real.exp (-100) = Real.exp (-20) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  exact (Real.exp_le_exp.mpr (by linarith)).trans_lt
    (he ▸ h.trans_lt (by norm_num))

theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

theorem acquisition_numbers (π : Equiv.Perm (Fin 11)) :
    acquisitionError π = 173455000556415 / 156250000000000000000000000 ∧
    acquisitionError π < 1111 / 10 ^ 15 ∧
    roleDoseBound (parameters π) 1 1 acquisitionEnd + acquisitionError π < 7601 / 10 ^ 11 ∧
    (7601 / 10 ^ 11 : ℝ) < relationCap ∧
    1 - (parameters π).activity.g + 2 * noiseLevel < (1 : ℝ) := by
  norm_num [acquisitionError, roleLinkError, roleActivityError, roleTargetError,
    roleRawError, roleLoss, roleDoseBound, parameters, relationCap,
    noiseLevel, acquisitionEnd, NNReal.coe_mk]

theorem query_numbers (π : Equiv.Perm (Fin 11)) :
    queryChange π < 2021 / 10 ^ 15 ∧
    relationCap + roleQueryChange (parameters π) 1 queryCap
      (queryLength + queryLength) (2 * noiseLevel) < queryCap ∧
    49999 / 100000 < roleCueTarget (parameters π) 1 queryCap ∧
    0 < roleCueActivity (parameters π) 1 queryCap (2 * noiseLevel) := by
  norm_num [queryChange, roleQueryChange, roleQueryRate, roleLoss, roleCueTarget,
    roleCueActivity, roleRawError, parameters, relationCap, queryCap,
    noiseLevel, queryLength, NNReal.coe_mk]

theorem demo_numbers (π : Equiv.Perm (Fin 11)) :
    (9 / 10 : ℝ) < 1 - (1 - Real.exp (-(parameters π).rate)) / (parameters π).rate ∧
    (2 * (parameters π).m * ((1 - (parameters π).β) + (parameters π).β * demoTarget) *
      demoTarget * (9 / 10)) < demoDose π ∧
    44662 / 10 ^ 13 < demoDose π := by
  have he := Real.exp_pos (-10)
  constructor
  · norm_num [parameters]
    linarith
  have hh : (2 * (parameters π).m * ((1 - (parameters π).β) +
      (parameters π).β * demoTarget) * demoTarget * (9 / 10)) < demoDose π := by
    norm_num [demoDose, roleDemoLower, demoTarget, parameters]
    linarith
  refine ⟨hh, lt_trans ?_ hh⟩
  norm_num [parameters, demoTarget]

theorem read_exponential (π : Equiv.Perm (Fin 11)) :
    Real.log 2 / (parameters π).activity.ν < (queryLength : ℝ) ∧
    Real.exp (-(parameters π).activity.ν *
      ((queryLength : ℝ) - Real.log 2 / (parameters π).activity.ν)) < 1 / 10 ^ 30 := by
  have hl := log_two_lt_one
  constructor
  · norm_num [parameters, queryLength, NNReal.coe_mk]
    linarith
  rw [neg_mul]
  apply exp_large
  norm_num [parameters, queryLength, NNReal.coe_mk]
  linarith

theorem blank_number (π : Equiv.Perm (Fin 11)) {t : ℝ} (ht : 9 / 100 ≤ t) :
    Real.exp (-(parameters π).activity.ν *
      (1 - 11 * relationCap / (parameters π).activity.σ) * t) < 1 / 10 ^ 30 ∧
    roleBlankBound (parameters π) 1 relationCap (2 * noiseLevel) t < 8051 / 10 ^ 17 := by
  have he : Real.exp (-((parameters π).activity.ν *
      (1 - 11 * relationCap / (parameters π).activity.σ) * t)) < 1 / 10 ^ 30 := by
    apply exp_large
    norm_num [parameters, relationCap]
    linarith
  have he' : Real.exp (-(parameters π).activity.ν *
      (1 - 11 * relationCap / (parameters π).activity.σ) * t) < 1 / 10 ^ 30 := by
    convert he using 2; ring
  refine ⟨he', ?_⟩
  unfold roleBlankBound
  norm_num [parameters, relationCap, noiseLevel] at he' ⊢
  linarith

theorem left_number (π : Equiv.Perm (Fin 11)) {t : ℝ} (ht : 9 / 100 ≤ t) :
    roleLeftScore (parameters π) 1 (queryError π)
      (roleBlankBound (parameters π) 1 relationCap (2 * noiseLevel) t)
      (2 * noiseLevel) < 3460 / 10 ^ 14 := by
  have hb := (blank_number π ht).2
  norm_num [roleLeftScore, roleLeftTarget, queryError, acquisitionError, queryChange,
    roleLinkError, roleActivityError, roleTargetError, roleRawError, roleLoss,
    roleQueryChange, roleQueryRate, parameters, relationCap, queryCap,
    noiseLevel, acquisitionEnd, queryLength, NNReal.coe_mk] at hb ⊢
  linarith

theorem right_number (π : Equiv.Perm (Fin 11)) :
    5321 / 10 ^ 13 < roleRightScore (parameters π) 1 queryCap
      (demoDose π) (queryError π) (2 * noiseLevel) queryLength := by
  have hw := (demo_numbers π).2.1
  have he := (read_exponential π).2
  have he0 := Real.exp_pos (-(parameters π).activity.ν *
    ((queryLength : ℝ) - Real.log 2 / (parameters π).activity.ν))
  have hr : 53222486 / 10 ^ 17 < roleRightTarget (parameters π) 1 queryCap
      (demoDose π) (queryError π) (2 * noiseLevel) := by
    apply lt_of_lt_of_le _ (le_max_left _ _)
    norm_num [roleCueActivity, roleCueTarget, queryError, acquisitionError, queryChange,
      roleLinkError, roleActivityError, roleTargetError, roleRawError, roleLoss,
      roleQueryChange, roleQueryRate, parameters, relationCap, queryCap, noiseLevel,
      acquisitionEnd, queryLength, demoTarget, NNReal.coe_mk] at hw ⊢
    linarith
  unfold roleRightScore
  have hm := mul_lt_mul_of_pos_right hr (show 0 < 1 - Real.exp
    (-(parameters π).activity.ν *
      ((queryLength : ℝ) - Real.log 2 / (parameters π).activity.ν)) by linarith)
  norm_num [parameters, noiseLevel] at hm he he0 ⊢
  linarith

theorem copy_number (π : Equiv.Perm (Fin 11)) :
    (parameters π).awareness < roleCueTarget (parameters π) 1 queryCap *
      (1 - Real.exp (-(parameters π).activity.ν * (queryLength : ℝ))) - 4 * (2 * noiseLevel) := by
  have he : Real.exp (-(parameters π).activity.ν * (queryLength : ℝ)) < 1 / 10 ^ 30 := by
    rw [neg_mul]
    apply exp_large
    norm_num [parameters, queryLength, NNReal.coe_mk]
  norm_num [parameters, roleCueTarget, roleRawError, queryCap, noiseLevel,
    queryLength, NNReal.coe_mk] at he ⊢
  linarith

/-- Smaller proved acquisition error preserves both printed read margins. -/
theorem read_numbers_of_error (π : Equiv.Perm (Fin 11)) {δ : ℝ}
    (hδ : δ ≤ queryError π) :
    δ < demoDose π ∧
    roleLeftScore (parameters π) 1 δ
      (roleBlankBound (parameters π) 1 relationCap (2 * noiseLevel)
        ((acquisitionEnd : ℝ) - blankStart)) (2 * noiseLevel) < (parameters π).action ∧
    (parameters π).action < roleRightScore (parameters π) 1 queryCap
      (demoDose π) δ (2 * noiseLevel) queryLength := by
  have hw := (demo_numbers π).2.2
  have hδnum : δ < 4 / 10 ^ 12 := by
    apply lt_of_le_of_lt hδ
    norm_num [queryError, acquisitionError, queryChange, roleLinkError,
      roleActivityError, roleTargetError, roleRawError, roleLoss, roleQueryChange,
      roleQueryRate, parameters, relationCap, queryCap, noiseLevel, acquisitionEnd, queryLength]
  refine ⟨by linarith, ?_, ?_⟩
  · have hl := left_number π (t := (acquisitionEnd : ℝ) - blankStart)
      (by norm_num [acquisitionEnd, blankStart])
    have hm : roleLeftScore (parameters π) 1 δ
        (roleBlankBound (parameters π) 1 relationCap (2 * noiseLevel)
          ((acquisitionEnd : ℝ) - blankStart)) (2 * noiseLevel) ≤
      roleLeftScore (parameters π) 1 (queryError π)
        (roleBlankBound (parameters π) 1 relationCap (2 * noiseLevel)
          ((acquisitionEnd : ℝ) - blankStart)) (2 * noiseLevel) := by
      unfold roleLeftScore roleLeftTarget
      norm_num [parameters]
      linarith
    exact (hm.trans_lt hl).trans (by norm_num [parameters])
  · have hx := (query_numbers π).2.2.2
    have ht : roleRightTarget (parameters π) 1 queryCap (demoDose π) (queryError π)
        (2 * noiseLevel) ≤ roleRightTarget (parameters π) 1 queryCap (demoDose π) δ
        (2 * noiseLevel) := by
      unfold roleRightTarget
      apply max_le_max _ le_rfl
      apply sub_le_sub_right
      apply div_le_div_of_nonneg_right _ (by norm_num [parameters, roleRawError, queryCap])
      have hm := mul_le_mul_of_nonneg_right (sub_le_sub_left hδ (demoDose π)) hx.le
      norm_num only [Nat.cast_ofNat, one_mul, mul_one]
      linarith
    have he := (read_exponential π).2
    have hm := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1 - Real.exp
      (-(parameters π).activity.ν * ((queryLength : ℝ) -
        Real.log 2 / (parameters π).activity.ν)) by linarith)
    have hr := right_number π
    unfold roleRightScore at hr ⊢
    have hbar : (parameters π).action < (5321 / 10 ^ 13 : ℝ) := by norm_num [parameters]
    linarith

end
end MindFormal.PageRole
