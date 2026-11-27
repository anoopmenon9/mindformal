import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Quantitative
noncomputable section

/-- LM1.15 retains the full numerator and both finite denominators. -/
theorem dose_turnover {G d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) (n : ℕ) :
    G*d*(n+1)/(σ*(1+d*(n+1))^2)-G*d*n/(σ*(1+d*n)^2)=
      G*d*(1-d^2*n*(n+1))/(σ*(1+d*n)^2*(1+d*(n+1))^2) := by
  have h₀ : 1+d*n ≠ 0 := ne_of_gt (by positivity)
  have h₁ : 1+d*(n+1) ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

/-- This room formula is conditional on held own support and background. -/
theorem target_room {z P D g α : ℝ} (hP : 0 < P) (hD : 0 ≤ D)
    (hα : 0 < α) (hg : 0 ≤ g) :
    α ≤ max (z/(P+D)-g) 0 ↔ D ≤ z/(g+α)-P := by
  have hd : 0 < P+D := by linarith
  have ha : 0 < g+α := by linarith
  constructor
  · intro h
    rcases le_max_iff.mp h with h | h
    · have hh : (g+α)*(P+D) ≤ z := (le_div_iff₀ hd).mp (by linarith)
      have hh' : P+D ≤ z/(g+α) := (le_div_iff₀ ha).mpr (by nlinarith)
      linarith
    · linarith
  · intro h
    have hh : (P+D)*(g+α) ≤ z := (le_div_iff₀ ha).mp (by linarith)
    have hh' : g+α ≤ z/(P+D) := (le_div_iff₀ hd).mpr (by nlinarith)
    exact (show α ≤ z/(P+D)-g by linarith).trans (le_max_left _ _)

/-- LM1.16 is an exact target crossing only under its held-support,
held-background and one-exponential-load hypotheses. -/
theorem fading_crossing {D s χ : ℝ} (hD : 0 < D) (hs : 0 < s) (hχ : 0 < χ) (t : ℝ) :
    D*Real.exp (-χ*t) ≤ s ↔ Real.log (D/s)/χ ≤ t := by
  have he : D*Real.exp (-χ*t) ≤ s ↔ Real.exp (-χ*t) ≤ s/D := by
    rw [le_div_iff₀ hD]
    simp only [mul_comm]
  rw [he,← Real.le_log_iff_exp_le (div_pos hs hD),div_le_iff₀ hχ,
    Real.log_div hD.ne' hs.ne',Real.log_div hs.ne' hD.ne']
  constructor <;> intro h <;> nlinarith

theorem zero_slack {D χ : ℝ} (hD : 0 < D) (t : ℝ) :
    ¬D*Real.exp (-χ*t) ≤ 0 := not_le.mpr (mul_pos hD (Real.exp_pos _))

theorem negative_slack {D χ s : ℝ} (hD : 0 ≤ D) (hs : s < 0) (t : ℝ) :
    ¬D*Real.exp (-χ*t) ≤ s := by
  have hh := mul_nonneg hD (Real.exp_pos (-χ*t)).le
  linarith

theorem persistent_load (persistent D χ s t : ℝ) :
    persistent+D*Real.exp (-χ*t) ≤ s ↔ D*Real.exp (-χ*t) ≤ s-persistent := by
  constructor <;> intro h <;> linarith

/-- A sufficiently long positive target interval supplies a finite
activity margin from any nonnegative entering activity. -/
theorem wait_margin {α γ ν h x : ℝ} (hα : 0 ≤ α) (hγ : 0 < γ) (hν : 0 < ν)
    (hwait : Real.log ((α+2*γ)/γ)/ν ≤ h)
    (hx : (α+2*γ)*(1-Real.exp (-ν*h)) ≤ x) : α+γ ≤ x := by
  have hA : 0 < α+2*γ := by linarith
  have he := (fading_crossing hA hγ hν h).mpr hwait
  nlinarith

theorem bar_variation (z P g α delta : ℝ) :
    z-(g+(α+delta))*P=(z-(g+α)*P)-P*delta := by ring

end
end MindFormal.A695LogicPaper.Quantitative
