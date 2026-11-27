import MindFormal.Example.TaskPreparations.References
import MindFormal.Example.PageBankArithmetic
import MindFormal.Tools.RationalExpr
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Verified comparison margins for the two MT18.3 semantic bits and native menu. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set

def lure (γ t : ℝ) := 22 / 100 * H t - γ * K t
def conclusion (γ t : ℝ) := 6 / 100 * H t + γ * K t

theorem lure_deriv (γ t : ℝ) :
    HasDerivAt (lure γ) ((22 / 100 - γ * t ^ 2 / 2) * Real.exp (-t)) t := by
  convert ((H_deriv t).const_mul (22 / 100)).sub ((K_deriv t).const_mul γ) using 1
  · funext s
    dsimp [lure]
  · ring

theorem exp_neg_two_bound : Real.exp (-2) < (136 / 1000 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le PageBank.exp_neg_one_bound.le 2
  have he : Real.exp (-2) = Real.exp (-1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  exact h.trans_lt (by norm_num)

theorem lure_middle {t : ℝ} (ht : t ∈ Icc (2 : ℝ) (41 / 20)) :
    lure (21 / 200) t < 159 / 1000 := by
  have he : Real.exp (-t) < 136 / 1000 :=
    (Real.exp_le_exp.mpr (by linarith [ht.1])).trans_lt exp_neg_two_bound
  have hp : 21 / 400 * t ^ 2 + 21 / 200 * t - 23 / 200 ≤ (321 / 1000 : ℝ) := by
    have hsq := mul_self_le_mul_self (show 0 ≤ t by linarith [ht.1]) ht.2
    nlinarith [ht.2]
  have hprod := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-t)).le
  dsimp [lure, H, K]
  nlinarith

theorem lure_uniform {γ t : ℝ} (hγ : 21 / 200 ≤ γ) (ht : 0 ≤ t) :
    lure γ t < 159 / 1000 := by
  have hmono : MonotoneOn (lure (21 / 200)) (Icc (0 : ℝ) 2) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 2)
      (fun x _ ↦ (lure_deriv (21 / 200) x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (lure_deriv (21 / 200) x).hasDerivWithinAt)
    intro x hx
    have hx' := interior_subset hx
    apply mul_nonneg _ (Real.exp_pos _).le
    have hsq := mul_self_le_mul_self hx'.1 hx'.2
    nlinarith
  have hanti : AntitoneOn (lure (21 / 200)) (Ici (41 / 20 : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (41 / 20))
      (fun x _ ↦ (lure_deriv (21 / 200) x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (lure_deriv (21 / 200) x).hasDerivWithinAt)
    intro x hx
    have hx' := interior_subset hx
    change 41 / 20 ≤ x at hx'
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    have hsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 41 / 20) hx'
    nlinarith
  have hsmall : lure γ t ≤ lure (21 / 200) t := by
    dsimp [lure]
    nlinarith [(HKJ_bounds ht).1]
  apply lt_of_le_of_lt hsmall
  by_cases h2 : t ≤ 2
  · exact (hmono ⟨ht, h2⟩ (by norm_num) h2).trans_lt (lure_middle (by norm_num))
  by_cases h3 : t ≤ 41 / 20
  · exact lure_middle ⟨(lt_of_not_ge h2).le, h3⟩
  · exact (hanti (by norm_num) (le_of_not_ge h3) (le_of_not_ge h3)).trans_lt
      (lure_middle (by norm_num))

theorem checking_good_margins {γ : ℝ} (hγ : 21 / 200 ≤ γ) :
    16 / 100 + 1 / 1000000 < conclusion γ 10 ∧
    lure γ 10 < 12 / 100 - 1 / 1000000 ∧
    ∀ t ∈ Icc (0 : ℝ) 10, lure γ t < 16 / 100 - 1 / 1000000 := by
  have he := PageBank.exp_neg_ten_bound
  have hK := (HKJ_bounds (show (0 : ℝ) ≤ 10 by norm_num)).1
  have hlower : (21 / 200 : ℝ) * K 10 ≤ γ * K 10 :=
    mul_le_mul_of_nonneg_right hγ hK
  refine ⟨?_, ?_, fun t ht ↦ (lure_uniform hγ ht.1).trans (by norm_num)⟩
  · dsimp [conclusion, H, K] at *
    nlinarith
  · dsimp [lure, H, K] at *
    nlinarith

theorem exp_neg_eleven_fifths : (11 / 100 : ℝ) < Real.exp (-(11 / 5)) := by
  have hu := exp_le_expUpper (y := 1 / 5) (by norm_num) (by norm_num)
  norm_num [expUpper, Finset.sum_range_succ, Nat.factorial] at hu
  have h1 : Real.exp 1 < (2719 / 1000 : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
  have he : Real.exp (11 / 5) = Real.exp 1 ^ 2 * Real.exp (1 / 5) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    norm_num
  have hb : Real.exp (11 / 5) < (100 / 11 : ℝ) := by
    rw [he]
    have hh := mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 2) hu
      (Real.exp_pos _).le (by positivity)
    exact hh.trans_lt (by norm_num)
  rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
  nlinarith

theorem checking_weak_low_margins :
    12 / 100 + 1 / 1000000 < lure (9 / 100) 10 ∧
    16 / 100 + 1 / 1000000 < lure (9 / 100) (11 / 5) ∧
    ∀ t ∈ Icc (0 : ℝ) 10, conclusion (9 / 100) t < 16 / 100 - 1 / 1000000 := by
  refine ⟨?_, ?_, ?_⟩
  · have he := PageBank.exp_neg_ten_bound
    have he0 := Real.exp_pos (-10)
    dsimp [lure, H, K]
    nlinarith
  · have he := exp_neg_eleven_fifths
    dsimp [lure, H, K]
    nlinarith
  · intro t ht
    have h := HKJ_bounds ht.1
    dsimp [conclusion]
    linarith [h.2.1, h.2.2.1, h.2.2.2]

end
end MindFormal.TaskPreparations
