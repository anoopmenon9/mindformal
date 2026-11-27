import MindFormal.Tools.ReflectedOU.Exponential
set_option linter.style.header false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

theorem clock_nonneg {ν G t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    0 ≤ clock ν G t := by
  unfold clock
  exact div_nonneg (mul_nonneg (sq_nonneg G)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))) (by positivity)

def clockNN {ν : ℝ} (hν : 0 < ν) (G : ℝ) (t : ℝ≥0) : ℝ≥0 :=
  ⟨clock ν G t,clock_nonneg hν t.coe_nonneg⟩

def inverseClock {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (s : ℝ≥0) : ℝ≥0 :=
  ⟨Real.log (1+2*ν*s/G^2)/(2*ν), div_nonneg
    (Real.log_nonneg (by
      have : 0 ≤ 2*ν*s/G^2 := by positivity
      linarith)) (by positivity)⟩

theorem clock_inverse {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (s : ℝ≥0) :
    clockNN hν G (inverseClock hν hG s) = s := by
  apply NNReal.eq
  change G^2*(Real.exp (2*ν*(Real.log (1+2*ν*s/G^2)/(2*ν)))-1)/(2*ν) = s
  rw [mul_div_cancel₀ _ (by positivity : 2*ν ≠ 0),
    Real.exp_log (by positivity : 0 < 1+2*ν*s/G^2)]
  field_simp
  ring

theorem inverse_clock {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) (t : ℝ≥0) :
    inverseClock hν hG (clockNN hν G t) = t := by
  apply NNReal.eq
  change Real.log (1+2*ν*(G^2*(Real.exp (2*ν*t)-1)/(2*ν))/G^2)/(2*ν) = t
  have he : 1+2*ν*(G^2*(Real.exp (2*ν*t)-1)/(2*ν))/G^2 = Real.exp (2*ν*t) := by
    field_simp
    ring
  rw [he,Real.log_exp]
  field_simp

theorem clockNN_strictMono {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) :
    StrictMono (clockNN hν G) := by
  intro a b hab
  change clock ν G a < clock ν G b
  unfold clock
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab (by positivity))) 1)
      (sq_pos_of_pos hG)) (by positivity)

theorem inverseClock_continuous {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) :
    Continuous (inverseClock hν hG) := by
  apply Continuous.subtype_mk
  apply Continuous.div_const
  apply Continuous.log (by fun_prop)
  intro s
  exact ne_of_gt (by positivity : 0 < 1+2*ν*(s : ℝ)/G^2)

theorem clockNN_continuous {ν G : ℝ} (hν : 0 < ν) :
    Continuous (clockNN hν G) := by
  apply Continuous.subtype_mk
  unfold clock
  fun_prop

theorem chi_tendsto {ν G : ℝ} (hν : 0 < ν) :
    Tendsto (chi ν G) atTop (𝓝 (G/Real.sqrt (2*ν))) := by
  have hlin : Tendsto (fun t : ℝ ↦ -2*ν*t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  have he := Real.tendsto_exp_atBot.comp hlin
  have hs := (((tendsto_const_nhds (x := (1 : ℝ))).sub he).div_const (2*ν)).sqrt.const_mul G
  change Tendsto (fun t : ℝ ↦ G*Real.sqrt ((1-Real.exp (-2*ν*t))/(2*ν)))
    atTop (𝓝 (G/Real.sqrt (2*ν)))
  have hl : G*Real.sqrt ((1-(0 : ℝ))/(2*ν)) = G/Real.sqrt (2*ν) := by
    rw [sub_zero,Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),Real.sqrt_one]
    ring
  rw [hl] at hs
  exact hs

end
end MindFormal.ReflectedOU
