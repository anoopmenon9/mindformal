import MindFormal.Tools.A641Practice.Query

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set

def queryDerivative (L z g θ J : ℝ) : ℝ :=
  θ*(L+J*z)*(z*J*((1-θ)*z+g*L)-L*((1-θ)*z-g*L))/
    ((1-θ)*J^2*((1-θ)*z-g*(L+J*z))^2)

theorem query_requirement_derivative {L z g θ J : ℝ}
    (hθ : θ < 1) (hJ : 0 < J) (hbranch : 0 < (1-θ)*z-g*(L+J*z)) :
    HasDerivAt (queryRequirement L z g θ) (queryDerivative L z g θ J) J := by
  have hd : (1-θ)*J*((1-θ)*z-g*(L+J*z)) ≠ 0 := by positivity
  have hN := ((((hasDerivAt_id J).mul_const z).const_add L).pow 2).const_mul θ
  have hD := ((hasDerivAt_id J).const_mul (1-θ)).mul
    (((((hasDerivAt_id J).mul_const z).const_add L).const_mul g).const_sub ((1-θ)*z))
  convert hN.div hD hd using 1
  · rfl
  · dsimp only [queryDerivative,id_eq,Pi.mul_apply,Pi.pow_apply]
    field_simp [show 1-θ ≠ 0 by linarith,hJ.ne',hbranch.ne']
    ring

theorem query_derivative_sign {L z g θ J : ℝ} (hL : 0 < L) (hz : 0 < z)
    (hg : 0 ≤ g) (hθ0 : 0 < θ) (hθ : θ < 1) (hJ : 0 < J)
    (hbranch : 0 < (1-θ)*z-g*(L+J*z)) :
    (queryDerivative L z g θ J < 0 ↔ J < queryTurning L z g θ) ∧
    (queryDerivative L z g θ J = 0 ↔ J = queryTurning L z g θ) ∧
    (0 < queryDerivative L z g θ J ↔ queryTurning L z g θ < J) := by
  have hpre : 0 < θ*(L+J*z) := by positivity
  have hden : 0 < (1-θ)*J^2*((1-θ)*z-g*(L+J*z))^2 := by positivity
  have hturn : 0 < z*((1-θ)*z+g*L) := by positivity
  dsimp only [queryDerivative,queryTurning]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hden,zero_mul,lt_div_iff₀ hturn]
    constructor <;> intro h
    · have hn : z*J*((1-θ)*z+g*L)-L*((1-θ)*z-g*L) < 0 := by nlinarith
      nlinarith only [hn]
    · have hn : z*J*((1-θ)*z+g*L)-L*((1-θ)*z-g*L) < 0 := by nlinarith only [h]
      exact mul_neg_of_pos_of_neg hpre hn
  · rw [div_eq_zero_iff,eq_div_iff hturn.ne']
    have hzden : (1-θ)*J^2*((1-θ)*z-g*(L+J*z))^2 ≠ 0 := hden.ne'
    simp only [hzden,or_false,mul_eq_zero,hpre.ne',false_or]
    constructor <;> intro h <;> nlinarith only [h]
  · rw [lt_div_iff₀ hden,zero_mul,div_lt_iff₀ hturn]
    constructor <;> intro h
    · have hn : 0 < z*J*((1-θ)*z+g*L)-L*((1-θ)*z-g*L) := by nlinarith
      nlinarith only [hn]
    · have hn : 0 < z*J*((1-θ)*z+g*L)-L*((1-θ)*z-g*L) := by nlinarith only [h]
      exact mul_pos hpre hn

theorem query_requirement_background {L L' z g θ J : ℝ}
    (hL : 0 < L) (hLL : L < L') (hz : 0 < z) (hg : 0 ≤ g)
    (hθ0 : 0 < θ) (hθ : θ < 1) (hJ : 0 < J)
    (hbranch : 0 < (1-θ)*z-g*(L'+J*z)) :
    queryRequirement L z g θ J < queryRequirement L' z g θ J := by
  have hB : (1-θ)*z-g*(L'+J*z) ≤ (1-θ)*z-g*(L+J*z) := by nlinarith
  have hD : 0 < (1-θ)*J*((1-θ)*z-g*(L'+J*z)) := by positivity
  have hDD : (1-θ)*J*((1-θ)*z-g*(L'+J*z)) ≤
      (1-θ)*J*((1-θ)*z-g*(L+J*z)) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have hN : θ*(L+J*z)^2 < θ*(L'+J*z)^2 := by
    apply mul_lt_mul_of_pos_left _ hθ0
    nlinarith [mul_pos hJ hz]
  dsimp only [queryRequirement]
  calc
    _ ≤ θ*(L+J*z)^2/((1-θ)*J*((1-θ)*z-g*(L'+J*z))) :=
      div_le_div_of_nonneg_left (by positivity) hD hDD
    _ < _ := (div_lt_div_iff_of_pos_right hD).mpr hN

end
end MindFormal.A641Practice
