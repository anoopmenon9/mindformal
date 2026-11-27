import MindFormal.Example.RetellingSeparation.Primitives
set_option linter.style.header false

/-! S3's exact finite positive original amplitudes. -/
namespace MindFormal.RetellingSeparation
noncomputable section

def noiseSize (failure : ℝ) : ℝ :=
  innovationAllowance / Real.sqrt (2*(horizon : ℝ)*Real.log (20000/failure))

theorem noiseSize_positive {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) :
    0 < noiseSize failure := by
  have hr : 1 < 20000/failure := (one_lt_div hf).mpr (by linarith)
  exact div_pos allowance_pos (Real.sqrt_pos.mpr
    (mul_pos (by norm_num [horizon]) (Real.log_pos hr)))

theorem noiseSize_squared {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) :
    (noiseSize failure)^2 * (2*(horizon : ℝ)*Real.log (20000/failure)) =
      innovationAllowance^2 := by
  have hr : 1 < 20000/failure := (one_lt_div hf).mpr (by linarith)
  have hl : 0 < 2*(horizon : ℝ)*Real.log (20000/failure) :=
    mul_pos (by norm_num [horizon]) (Real.log_pos hr)
  rw [noiseSize, div_pow, Real.sq_sqrt hl.le]
  exact div_mul_cancel₀ _ hl.ne'

theorem noiseSize_calibration {failure : ℝ} (hf : 0 < failure) (hf1 : failure < 1 / 10) :
    2*Real.exp (-(innovationAllowance^2 /
      (2*(noiseSize failure)^2*(horizon : ℝ)))) = failure/10000 := by
  have hs := noiseSize_positive hf hf1
  have hq := noiseSize_squared hf hf1
  have hden : 2*(noiseSize failure)^2*(horizon : ℝ) ≠ 0 := by
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hs)) (by norm_num [horizon]))
  have he : innovationAllowance^2 / (2*(noiseSize failure)^2*(horizon : ℝ)) =
      Real.log (20000/failure) := by
    apply (div_eq_iff hden).mpr
    nlinarith [hq]
  rw [he, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hf)]
  field_simp ; norm_num

end
end MindFormal.RetellingSeparation
