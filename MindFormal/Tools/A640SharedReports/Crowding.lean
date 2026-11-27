import Mathlib.Tactic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640SharedReports
noncomputable section

/-- The displayed support and the COMPLETE positive retained pool are fixed
in this held comparison. Every added display contributes ell to that pool. -/
theorem crowding_iff {J P ell theta N:ℝ} (hell:0<ell) (htheta:0<theta)
    (hpool:0<P+(N-2)*ell) :
    theta ≤ J/(P+(N-2)*ell) ↔ N ≤ 2+(J/theta-P)/ell := by
  rw [le_div_iff₀ hpool]
  constructor
  · intro h
    have hh:(P+(N-2)*ell) ≤ J/theta := (le_div_iff₀ htheta).mpr (by nlinarith only [h])
    have hn:N-2 ≤ (J/theta-P)/ell := (le_div_iff₀ hell).mpr (by linarith)
    linarith
  · intro h
    have hn:N-2 ≤ (J/theta-P)/ell := by linarith
    have hh:=(le_div_iff₀ hell).mp hn
    have hp:P+(N-2)*ell ≤ J/theta := by linarith
    have hfinal:=(le_div_iff₀ htheta).mp hp
    nlinarith only [hfinal]

theorem crowding_numbers :
    (1:ℝ)/(3+(6-2)*(1/2))=1/5 ∧
    (∀ N:ℕ,2 ≤ N → N ≤ 5 → (1:ℝ)/5<1/(3+((N:ℝ)-2)*(1/2))) ∧
    (∀ N:ℕ,7 ≤ N → 1/(3+((N:ℝ)-2)*(1/2))<(1:ℝ)/5) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro N h2 h5
    have hn0:(0:ℝ) ≤ N:=Nat.cast_nonneg _
    have hn5:(N:ℝ) ≤ 5:=by exact_mod_cast h5
    have hp:0<3+((N:ℝ)-2)*(1/2):=by linarith
    rw [div_lt_div_iff₀ (by norm_num:0<(5:ℝ)) hp]
    linarith
  · intro N h7
    have hn7:(7:ℝ) ≤ N:=by exact_mod_cast h7
    have hp:0<3+((N:ℝ)-2)*(1/2):=by linarith
    rw [div_lt_div_iff₀ hp (by norm_num:0<(5:ℝ))]
    linarith
end
end MindFormal.A640SharedReports
