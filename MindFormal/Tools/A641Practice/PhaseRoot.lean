import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section

def phaseRoot (p M1 M0 W1 W0 : ℝ) : ℝ :=
  (p*M1*W1+(1-p)*M0*W0)/(p*M1+(1-p)*M0)

theorem phase_denominator_pos {p M1 M0 : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hM1 : 0 < M1) (hM0 : 0 < M0) : 0 < p*M1+(1-p)*M0 := by positivity

theorem phase_zero_iff {p M1 M0 L W1 W0 W : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hM1 : 0 < M1) (hM0 : 0 < M0) (hL : 0 < L) :
    p*M1*(L*(W1-W))+(1-p)*M0*(L*(W0-W)) = 0 ↔
      W = phaseRoot p M1 M0 W1 W0 := by
  dsimp only [phaseRoot]
  rw [eq_div_iff (phase_denominator_pos hp hp1 hM1 hM0).ne']
  constructor <;> intro h <;> nlinarith

theorem phase_displacement {p M1 M0 W1 W0 : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hM1 : 0 < M1) (hM0 : 0 < M0) :
    phaseRoot p M1 M0 W1 W0-(p*W1+(1-p)*W0) =
      p*(1-p)*(M1-M0)*(W1-W0)/(p*M1+(1-p)*M0) := by
  dsimp only [phaseRoot]
  field_simp [(phase_denominator_pos hp hp1 hM1 hM0).ne']
  ring

theorem phase_gain_change {p high low M0 W1 W0 : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hhigh : 0 < high) (hlow : 0 < low) (hM0 : 0 < M0) :
    phaseRoot p high M0 W1 W0-phaseRoot p low M0 W1 W0 =
      p*(1-p)*M0*(high-low)*(W1-W0)/
        ((p*high+(1-p)*M0)*(p*low+(1-p)*M0)) := by
  dsimp only [phaseRoot]
  field_simp [(phase_denominator_pos hp hp1 hhigh hM0).ne',
    (phase_denominator_pos hp hp1 hlow hM0).ne']
  ring

end
end MindFormal.A641Practice
