import MindFormal.Example.A640SharedReports.PairBounds

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports.Source.Pair
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def exportTarget (floor P Q quenched:Bool):Fin 3→ℝ:=
  normalizedTarget (if floor then 12 else 1) (1/10000000)
    (A640SharedReports.Pair.exportWord P Q quenched)

theorem export_target_table (P Q quenched:Bool):
    (1/2-1/10000000 ≤ exportTarget false P Q false 1) ∧
    (exportTarget false P Q false 0 ≤ 1/4) ∧
    (exportTarget false P Q quenched 1 ≤ 3/4) ∧
    (P=false → exportTarget false P Q quenched 0=0) ∧
    (P=true → 1/2-1/10000000 ≤ exportTarget false P Q true 0) ∧
    (exportTarget false P Q true 1=0) ∧
    (exportTarget true P Q quenched 0 ≤ 1/13) ∧
    (Q=false → exportTarget true P Q false 1 ≤ 1/7) ∧
    (Q=true → 3/16-1/10000000 ≤ exportTarget true P Q false 1) ∧
    (∀ floor,exportTarget floor P Q quenched 2=0):=by
  cases P <;> cases Q <;> cases quenched <;>
    norm_num [exportTarget,normalizedTarget,pool,A640SharedReports.Pair.exportWord,
      Fin.sum_univ_three]

theorem exp_neg_one_three_eighths:Real.exp (-1:ℝ) ≤ 3/8:=by
  rw [Real.exp_neg,←one_div]
  have he:(8/3:ℝ) ≤ Real.exp 1:=by linarith [Real.exp_one_gt_d9]
  exact (one_div_le_one_div_of_le (by norm_num) he).trans_eq (by norm_num)

theorem exp_five_micro {t:ℝ} (ht:(1/200000:ℝ) ≤ t):
    Real.exp (-1000000*t) ≤ (3/8:ℝ)^5:=by
  have hh:Real.exp (-1000000*t) ≤ Real.exp (-5:ℝ):=Real.exp_le_exp.mpr (by linarith)
  have he:Real.exp (-5:ℝ)=Real.exp (-1:ℝ)^5:=by rw [←Real.exp_nat_mul];norm_num
  exact hh.trans (he ▸ pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_three_eighths 5)

theorem exp_nat_micro (n:ℕ):Real.exp (-1000000*((n:ℝ)/1000000)) ≤ (2/5:ℝ)^n:=by
  have he:Real.exp (-1000000*((n:ℝ)/1000000))=Real.exp (-1:ℝ)^n:=by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos _).le A617Judgment.exp_neg_one_upper n

theorem response_lower {y x d t c e:ℝ} (hx:0 ≤ x) (hy:c ≤ y) (hd:d ≤ c)
    (he:Real.exp (-1000000*t) ≤ e) (he1:e ≤ 1):
    (c-d)*(1-e) ≤ referenceActivity 1000000 (y-d) x t:=by
  have hb:0 ≤ 1-e:=by linarith
  have hm:=mul_le_mul (sub_le_sub_right hy d) (by linarith : 1-e ≤ 1-Real.exp (-1000000*t))
    hb (by linarith : 0 ≤ y-d)
  unfold referenceActivity
  linarith [mul_nonneg hx (Real.exp_pos (-1000000*t)).le]

theorem response_upper {y x d t Y X e:ℝ} (hx:x ≤ X) (hX:0 ≤ X) (hy:y ≤ Y)
    (hd:0 ≤ Y+d) (ht:0 ≤ t) (he:e ≤ Real.exp (-1000000*t)):
    referenceActivity 1000000 (y+d) x t ≤ X+(Y+d)*(1-e):=by
  have he1:Real.exp (-1000000*t) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith)
  have hm:=mul_le_mul (add_le_add_right hy d)
    (by linarith : 1-Real.exp (-1000000*t) ≤ 1-e) (by linarith) (by linarith [hd])
  have hm':=mul_le_mul hx he1 (Real.exp_pos _).le hX
  unfold referenceActivity
  nlinarith

end
end MindFormal.A640SharedReports.Source.Pair
