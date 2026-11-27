import MindFormal.Run.LearningBrownianEvent

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
open scoped BigOperators NNReal

variable (J : Type*) [Fintype J] [Nonempty J]

/-- A finite-source excursion level for any strictly positive requested
failure allowance. This scales the original Brownian sources only. -/
def finiteSourceLevel (H : ℝ≥0) (ζ : ℝ) : ℝ :=
  10*((H:ℝ)+1+|Real.log (ζ/(2*Fintype.card J))|)

omit [Nonempty J] in
theorem finiteSourceLevel_positive (H : ℝ≥0) (ζ : ℝ) :
    0 < finiteSourceLevel J H ζ := by
  unfold finiteSourceLevel
  positivity

theorem finiteSourceLevel_failure (H : ℝ≥0) {ζ : ℝ} (hζ : 0 < ζ) :
    sourceExcursionFailure H (fun _ : J ↦ finiteSourceLevel J H ζ) ≤ ζ := by
  by_cases hH : H=0
  · rw [sourceExcursionFailure,ite_eq_left hH]
    exact hζ.le
  have hHp : 0 < (H:ℝ) := by
    exact_mod_cast (lt_of_le_of_ne (show (0:ℝ≥0) ≤ H from zero_le) (Ne.symm hH))
  have hcard : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have hratio : 0 < ζ/(2*Fintype.card J) := div_pos hζ (by positivity)
  have hex : -(finiteSourceLevel J H ζ)^2/(2*(H:ℝ)) ≤
      Real.log (ζ/(2*Fintype.card J)) := by
    apply le_trans (b := -|Real.log (ζ/(2*Fintype.card J))|)
    · apply (div_le_iff₀ (by positivity)).mpr
      unfold finiteSourceLevel
      have hn := abs_nonneg (Real.log (ζ/(2*Fintype.card J)))
      have hm := mul_nonneg H.coe_nonneg hn
      nlinarith [sq_nonneg (H:ℝ),sq_nonneg |Real.log (ζ/(2*Fintype.card J))|]
    · exact neg_abs_le _
  unfold sourceExcursionFailure
  rw [ite_eq_right hH]
  calc
    _ ≤ ∑ _j : J,2*Real.exp (Real.log (ζ/(2*Fintype.card J))) :=
      Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hex) (by norm_num)
    _ = ζ := by
      rw [Real.exp_log hratio]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp

end
end MindFormal.A695LearningValue
