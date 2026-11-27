import MindFormal.Example.Coholding.SourceExperiment
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! L85: an explicit finite residual/noise allowance and strictly positive
loading family. The two-arm price retains every required original source. -/
namespace MindFormal.CoholdingSource
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

def shortHorizon : ℝ≥0 := horizon epsilon epsilon_positive.le
def noiseAllowance : ℝ := (epsilon : ℝ)^3
def allowances : Coord → ℝ := fun _ ↦ noiseAllowance
def mismatchBudget : ℝ := 1000000*(epsilon : ℝ)^2*shortHorizon
def transferError : ℝ := 2*(0+‖allowances‖+mismatchBudget)*Real.exp (2*1000000*shortHorizon)
def errorCap : ℝ := 1000000000*(epsilon : ℝ)^3

theorem short_horizon_value : (shortHorizon : ℝ) = 40*(epsilon : ℝ) := rfl

theorem short_horizon_positive : (0 : ℝ) < shortHorizon := by
  rw [short_horizon_value]
  norm_num [epsilon]

theorem allowance_positive : 0 < noiseAllowance := by norm_num [noiseAllowance,epsilon]

theorem allowances_norm_bound : ‖allowances‖ ≤ noiseAllowance := by
  apply (pi_norm_le_iff_of_nonneg allowance_positive.le).mpr
  intro c
  exact le_of_eq (Real.norm_of_nonneg allowance_positive.le)

theorem transfer_error_bound : transferError ≤ errorCap ∧ errorCap < (epsilon : ℝ)^2/10000 ∧
    transferError < 1/5 := by
  have hh : 2*1000000*(shortHorizon : ℝ) ≤ 1 := by rw [short_horizon_value]; norm_num [epsilon]
  have he : Real.exp (2*1000000*shortHorizon) ≤ 3 :=
    (Real.exp_le_exp.mpr hh).trans Real.exp_one_lt_three.le
  have hb : 0 ≤ 2*(0+‖allowances‖+mismatchBudget) := by
    unfold mismatchBudget
    positivity
  have ht : transferError ≤ errorCap := by
    have hx := mul_le_mul_of_nonneg_left he hb
    change transferError ≤ 2*(0+‖allowances‖+mismatchBudget)*3 at hx
    apply hx.trans
    unfold errorCap mismatchBudget
    rw [short_horizon_value]
    have hn := allowances_norm_bound
    norm_num [epsilon,noiseAllowance] at hn ⊢
    linarith
  have hc : errorCap < (epsilon : ℝ)^2/10000 := by norm_num [errorCap,epsilon]
  exact ⟨ht,hc,ht.trans_lt (by norm_num [errorCap,epsilon])⟩

def noiseSize (ζ : ℝ) : ℝ :=
  noiseAllowance/Real.sqrt (2*shortHorizon*Real.log (60/ζ))

theorem calibration_log_positive {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    0 < Real.log (60/ζ) := by
  apply Real.log_pos
  apply (lt_div_iff₀ hζ).mpr
  linarith

theorem noise_size_positive {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) : 0 < noiseSize ζ := by
  apply div_pos allowance_positive (Real.sqrt_pos.mpr _)
  exact mul_pos (mul_pos (by norm_num) short_horizon_positive) (calibration_log_positive hζ hζ1)

theorem paired_calibration {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    60*Real.exp (-(noiseAllowance^2/(2*(noiseSize ζ)^2*shortHorizon))) = ζ := by
  have hl := calibration_log_positive hζ hζ1
  have hd : 0 < 2*(shortHorizon : ℝ)*Real.log (60/ζ) :=
    mul_pos (mul_pos (by norm_num) short_horizon_positive) hl
  have hs := Real.sqrt_pos.mpr hd
  have he := noise_size_positive hζ hζ1
  have hden : 2*(noiseSize ζ)^2*shortHorizon*Real.log (60/ζ) = noiseAllowance^2 := by
    unfold noiseSize
    field_simp
    rw [Real.sq_sqrt hd.le]
    ring
  have hratio : noiseAllowance^2/(2*(noiseSize ζ)^2*shortHorizon) = Real.log (60/ζ) := by
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
      (pow_ne_zero 2 he.ne')) (ne_of_gt short_horizon_positive))).mpr
    nlinarith [hden]
  rw [hratio,Real.exp_neg,Real.exp_log (div_pos (by norm_num) hζ)]
  field_simp

def isNoisy : Coord → Bool := fun c ↦
  match c with | .inr (.inr (.inr _)) => false | _ => true

def noisyRows : Finset Coord := Finset.univ.filter fun c ↦ isNoisy c = true

theorem noisy_rows_card : noisyRows.card = 15 := by decide +kernel

attribute [local instance] Classical.decEq Classical.propDecidable

theorem loading_filter (e : ℝ) (he : 0 < e) :
    Finset.univ.filter (fun c ↦ rowLoading e c ≠ 0) = noisyRows := by
  apply Finset.ext
  intro c
  rw [Finset.mem_filter]
  unfold noisyRows
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  rcases c with ij | (i | (iba | il)) <;>
    simp [rowLoading,isNoisy,he.ne']

theorem row_price (e : ℝ) (he : 0 < e) :
    (∑ c ∈ Finset.univ.filter (fun c ↦ rowLoading e c ≠ 0),
      2*Real.exp (-(allowances c^2/(2*(rowLoading e c)^2*shortHorizon)))) =
      30*Real.exp (-(noiseAllowance^2/(2*e^2*shortHorizon))) := by
  rw [loading_filter e he]
  have hr : ∀ c ∈ noisyRows, rowLoading e c = e := by
    intro c hc
    have hh : isNoisy c = true := (Finset.mem_filter.mp hc).2
    rcases c with ij | (i | (iba | il)) <;> simp_all [isNoisy,rowLoading]
  calc
    _ = ∑ _c ∈ noisyRows, 2*Real.exp (-(noiseAllowance^2/(2*e^2*shortHorizon))) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [hr c hc]
      rfl
    _ = _ := by rw [Finset.sum_const,noisy_rows_card]; norm_num; ring

end
end MindFormal.CoholdingSource
