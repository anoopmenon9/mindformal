import MindFormal.Example.Coholding.CH1.LocalBounds
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The finite CH1 residual/noise budget. Every one of the eighteen
original noisy scalar coordinates is charged, in both native arms. -/
namespace MindFormal.CoholdingCH1
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def noiseAllowance : ℝ := (epsilon:ℝ)^3
def allowances : Coord → ℝ := fun _ ↦ noiseAllowance
def mismatchBudget : ℝ := 2*(10:ℝ)^25*(epsilon:ℝ)^2*finiteHorizon
def transferError : ℝ := 2*(0+‖allowances‖+mismatchBudget)*Real.exp (2*(10:ℝ)^25*finiteHorizon)
def errorCap : ℝ := (10:ℝ)^30*(epsilon:ℝ)^3

theorem allowance_positive : 0 < noiseAllowance := by norm_num [noiseAllowance,epsilon]
theorem allowances_norm_bound : ‖allowances‖ ≤ noiseAllowance := by
  apply (pi_norm_le_iff_of_nonneg allowance_positive.le).mpr
  intro c
  exact le_of_eq (Real.norm_of_nonneg allowance_positive.le)

theorem transfer_error_bound : transferError ≤ errorCap ∧ errorCap < (epsilon:ℝ)^2/10000 ∧
    transferError < 1/5 := by
  have hh : 2*(10:ℝ)^25*(finiteHorizon:ℝ) ≤ 1 := by rw [horizon_value]; norm_num [epsilon]
  have he : Real.exp (2*(10:ℝ)^25*finiteHorizon) ≤ 3 :=
    (Real.exp_le_exp.mpr hh).trans Real.exp_one_lt_three.le
  have hb : 0 ≤ 2*(0+‖allowances‖+mismatchBudget) := by unfold mismatchBudget; positivity
  have ht : transferError ≤ errorCap := by
    have hx := mul_le_mul_of_nonneg_left he hb
    change transferError ≤ 2*(0+‖allowances‖+mismatchBudget)*3 at hx
    apply hx.trans
    unfold errorCap mismatchBudget
    rw [horizon_value]
    have hn := allowances_norm_bound
    norm_num [epsilon,noiseAllowance] at hn ⊢
    linarith
  have hc : errorCap < (epsilon:ℝ)^2/10000 := by norm_num [errorCap,epsilon]
  exact ⟨ht,hc,ht.trans_lt (by norm_num [errorCap,epsilon])⟩

def noiseSize (ζ : ℝ) : ℝ := noiseAllowance/Real.sqrt (2*finiteHorizon*Real.log (72/ζ))

theorem calibration_log_positive {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    0 < Real.log (72/ζ) := by
  apply Real.log_pos
  apply (lt_div_iff₀ hζ).mpr
  linarith

theorem noise_size_positive {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) : 0 < noiseSize ζ := by
  apply div_pos allowance_positive (Real.sqrt_pos.mpr _)
  exact mul_pos (mul_pos (by norm_num) horizon_positive) (calibration_log_positive hζ hζ1)

theorem paired_calibration {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    72*Real.exp (-(noiseAllowance^2/(2*(noiseSize ζ)^2*finiteHorizon))) = ζ := by
  have hl := calibration_log_positive hζ hζ1
  have hd : 0 < 2*(finiteHorizon:ℝ)*Real.log (72/ζ) :=
    mul_pos (mul_pos (by norm_num) horizon_positive) hl
  have he := noise_size_positive hζ hζ1
  have hden : 2*(noiseSize ζ)^2*finiteHorizon*Real.log (72/ζ) = noiseAllowance^2 := by
    unfold noiseSize
    field_simp
    rw [Real.sq_sqrt hd.le]
    ring
  have hratio : noiseAllowance^2/(2*(noiseSize ζ)^2*finiteHorizon) = Real.log (72/ζ) := by
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0)
      (pow_ne_zero 2 he.ne')) (ne_of_gt horizon_positive))).mpr
    nlinarith [hden]
  rw [hratio,Real.exp_neg,Real.exp_log (div_pos (by norm_num) hζ)]
  field_simp

def isNoisy : Coord → Bool
  | .inr (.inr (.inr _)) => false
  | _ => true

def rowLoading (e : ℝ) : Coord → ℝ
  | .inr (.inr (.inr _)) => 0
  | _ => e

def noisyRows : Finset Coord := Finset.univ.filter fun c ↦ isNoisy c = true
theorem noisy_rows_card : noisyRows.card = 18 := by decide +kernel
attribute [local instance] Classical.decEq Classical.propDecidable

theorem loading_filter (e : ℝ) (he : 0 < e) :
    Finset.univ.filter (fun c ↦ rowLoading e c ≠ 0) = noisyRows := by
  apply Finset.ext
  intro c
  rw [Finset.mem_filter]
  unfold noisyRows
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  rcases c with ij | (i | (iba | il)) <;> simp [rowLoading,isNoisy,he.ne']

theorem row_price (e : ℝ) (he : 0 < e) :
    (∑ c ∈ Finset.univ.filter (fun c ↦ rowLoading e c ≠ 0),
      2*Real.exp (-(allowances c^2/(2*(rowLoading e c)^2*finiteHorizon)))) =
      36*Real.exp (-(noiseAllowance^2/(2*e^2*finiteHorizon))) := by
  rw [loading_filter e he]
  have hr : ∀ c ∈ noisyRows, rowLoading e c = e := by
    intro c hc
    have hh : isNoisy c = true := (Finset.mem_filter.mp hc).2
    rcases c with ij | (i | (iba | il)) <;> simp_all [isNoisy,rowLoading]
  calc
    _ = ∑ _c ∈ noisyRows, 2*Real.exp (-(noiseAllowance^2/(2*e^2*finiteHorizon))) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [hr c hc]
      rfl
    _ = _ := by rw [Finset.sum_const,noisy_rows_card]; norm_num; ring

end
end MindFormal.CoholdingCH1
