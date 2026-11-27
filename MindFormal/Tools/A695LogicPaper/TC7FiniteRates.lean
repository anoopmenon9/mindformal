import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.TC7
noncomputable section

/-- Every finite relaxation and reciprocal budget is attained by a
positive rational rate. The proof selects a finite natural rate; no
infinite-rate dynamics is introduced. -/
theorem exists_fast_rational (A : ℝ) {τ δ : ℝ} (hτ : 0<τ) (hδ : 0<δ) :
    ∃ q : ℚ,0<q ∧ A<(q : ℝ) ∧
      Real.exp (-(q : ℝ)*τ)<δ ∧ 1/(q : ℝ)<δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (max A (max (1/δ) (1/(τ*δ)))))
  have hn1 : (1 : ℝ)<n := (le_max_left _ _).trans_lt hn
  have hnA : A<(n : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hn
  have hni : 1/δ<(n : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans_lt hn
  have hnt : 1/(τ*δ)<(n : ℝ) :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans_lt hn
  have hn0 : 0<(n : ℝ) := by linarith
  have hprod : 1<(n : ℝ)*τ*δ := by
    have h := (div_lt_iff₀ (mul_pos hτ hδ)).mp hnt
    nlinarith
  have he := Real.add_one_le_exp ((n : ℝ)*τ)
  have hcancel : Real.exp ((n : ℝ)*τ)*Real.exp (-(n : ℝ)*τ)=1 := by
    rw [← Real.exp_add]
    have hz : (n : ℝ)*τ+-(n : ℝ)*τ=0 := by ring
    rw [hz,Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(n : ℝ)*τ)).le
  rw [hcancel] at hm
  refine ⟨n,by exact_mod_cast hn0,by exact_mod_cast hnA,?_,?_⟩
  · norm_num only [Rat.cast_natCast,Rat.cast_neg]
    by_contra hh
    have hh' : δ ≤ Real.exp (-(n : ℝ)*τ) := le_of_not_gt hh
    have h := mul_le_mul_of_nonneg_left hh'
      (by positivity : 0 ≤ (n : ℝ)*τ+1)
    nlinarith
  · norm_num only [Rat.cast_natCast,Rat.cast_div,Rat.cast_one]
    apply (div_lt_iff₀ hn0).mpr
    have h := (div_lt_iff₀ hδ).mp hni
    nlinarith

end
end MindFormal.A695LogicPaper.TC7
