import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.CueRead
noncomputable section

/-- A full recurrent pool costs its numerator error and its actual extra
pool mass. Both denominators remain in the calculation. -/
theorem fraction_error {σ P P₀ q r M D E : ℝ}
    (hσ : 0 < σ) (hP₀ : σ ≤ P₀) (hP : P₀ ≤ P)
    (hq : 0 ≤ q) (hqM : q ≤ M) (hD : P-P₀ ≤ D)
    (hE : |r-q| ≤ E) :
    |r/P-q/P₀| ≤ E/σ+M*D/σ^2 := by
  have hp₀ : 0 < P₀ := hσ.trans_le hP₀
  have hp : 0 < P := hp₀.trans_le hP
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hE
  have hD0 : 0 ≤ D := (sub_nonneg.mpr hP).trans hD
  have hM : 0 ≤ M := hq.trans hqM
  have h₁ : |r/P-q/P| ≤ E/σ := by
    rw [← sub_div,abs_div,abs_of_pos hp]
    exact div_le_div₀ hE0 hE hσ (hP₀.trans hP)
  have h₂ : |q/P-q/P₀| ≤ M*D/σ^2 := by
    have he : q/P-q/P₀= -(q/P₀*((P-P₀)/P)) := by field_simp; ring
    rw [he,abs_neg,abs_of_nonneg (mul_nonneg (div_nonneg hq hp₀.le)
      (div_nonneg (sub_nonneg.mpr hP) hp.le))]
    have ha : q/P₀ ≤ M/σ := div_le_div₀ hM hqM hσ hP₀
    have hb : (P-P₀)/P ≤ D/σ :=
      div_le_div₀ hD0 hD hσ (hP₀.trans hP)
    calc
      _ ≤ M/σ*(D/σ) := mul_le_mul ha hb
        (div_nonneg (sub_nonneg.mpr hP) hp.le) (div_nonneg hM hσ.le)
      _ = _ := by ring
  exact (abs_sub_le (r/P) (q/P) (q/P₀)).trans (add_le_add h₁ h₂)

end
end MindFormal.A695LogicPaper.CueRead
