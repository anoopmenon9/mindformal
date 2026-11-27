import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section

/-- Positive noise may be selected below any previously fixed accuracy cap.
The horizon is fixed before this selection. -/
theorem exists_positive_price {H b A ζ cap : ℝ} (hH : 0 < H) (hb : 0 < b)
    (hA : 1 ≤ A) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hcap : 0 < cap) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ cap ∧
      A*Real.exp (-(b^2/(2*H*ε^2))) ≤ ζ := by
  have hA0 : 0 < A := by linarith
  have hratio : 1 < A/ζ := (one_lt_div hζ).mpr (by linarith)
  let D := Real.log (A/ζ)
  have hD : 0 < D := Real.log_pos hratio
  let r := Real.sqrt (2*H*D)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2=2*H*D := Real.sq_sqrt (by positivity)
  let ε := min cap (b/r)
  have hε : 0 < ε := lt_min hcap (div_pos hb hr)
  have hsq : ε^2 ≤ (b/r)^2 :=
    (sq_le_sq₀ hε.le (div_pos hb hr).le).2 (min_le_right _ _)
  have hp : (b/r)^2*(2*H*D)=b^2 := by
    rw [← hr2]
    field_simp
  have hbnd : ε^2*(2*H*D) ≤ b^2 := by
    calc
      _ ≤ (b/r)^2*(2*H*D) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := hp
  have hexp : D ≤ b^2/(2*H*ε^2) := (le_div_iff₀ (by positivity)).2 (by nlinarith)
  refine ⟨ε,hε,min_le_left _ _,?_⟩
  calc
    A*Real.exp (-(b^2/(2*H*ε^2))) ≤ A*Real.exp (-D) := by
      gcongr
    _ = ζ := by
      rw [Real.exp_neg,Real.exp_log (by positivity : 0 < A/ζ)]
      field_simp

end
end MindFormal.ReceiptTiming
