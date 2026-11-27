import MindFormal.Example.A630MenuSearch.LaunchInputs
set_option linter.style.header false

namespace MindFormal.A630MenuSearch.Launch
noncomputable section
open Set
open scoped BigOperators
variable {noise : ℝ} {two : Bool} (P : Path noise two)

theorem Path.totals_nonneg (t : ℝ) :
    0 ≤ newTotal (P.G.state t) ∧ 0 ≤ oldTotal (P.G.state t) :=
  ⟨Finset.sum_nonneg fun _ _ ↦ (P.G.realPath t).property.1 _,
    add_nonneg ((P.G.realPath t).property.1 5) ((P.G.realPath t).property.1 6)⟩

theorem denominator_positive {S R : ℝ} (hS : 0 ≤ S) (hR : 0 ≤ R) :
    0 < denominator S R := by dsimp [denominator, newInput, oldInput]; positivity

theorem Path.old_target {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8)
    (hR : oldTotal (P.G.state t) ≤ 758 / 1000) (i : Fin 7) (hi : 5 ≤ i.val) :
    P.G.target i t ≤ 3787 / 10000 := by
  have hn := P.totals_nonneg t
  have hd := denominator_positive hn.1 hn.2
  have hg : normalizedTarget (1 / 10) (1 / 20) (nominal (P.G.state t)) i ≤
      1893 / 5000 := by
    rw [normalizedTarget, nominal_pool]
    simp only [nominal, not_lt.mpr hi, ite_false]
    apply max_le _ (by norm_num)
    rw [sub_le_iff_le_add, div_le_iff₀ hd]
    dsimp only [newInput, oldInput, denominator]
    nlinarith only [hn.1, hR]
  have he := (abs_le.mp (P.target_error ht i)).2
  linarith

theorem Path.new_target_low {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8)
    (hS : newTotal (P.G.state t) ≤ 201 / 10000) (i : Fin 7) (hi : i.val < 5) :
    P.G.target i t ≤ 1 / 300 := by
  have hn := P.totals_nonneg t
  have hd := denominator_positive hn.1 hn.2
  have hg : normalizedTarget (1 / 10) (1 / 20) (nominal (P.G.state t)) i ≤
      3 / 1000 := by
    rw [normalizedTarget, nominal_pool]
    simp only [nominal, hi, ite_true]
    apply max_le _ (by norm_num)
    rw [sub_le_iff_le_add, div_le_iff₀ hd]
    dsimp only [newInput, oldInput, denominator]
    nlinarith only [hS, hn.2]
  have he := (abs_le.mp (P.target_error ht i)).2
  linarith

theorem Path.new_target_high {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8)
    (hS : 399 / 10000 ≤ newTotal (P.G.state t))
    (hR : oldTotal (P.G.state t) ≤ 758 / 1000) (i : Fin 7) (hi : i.val < 5) :
    41 / 2000 ≤ P.G.target i t := by
  have hn := P.totals_nonneg t
  have hd := denominator_positive hn.1 hn.2
  have hg : 2051 / 100000 ≤
      normalizedTarget (1 / 10) (1 / 20) (nominal (P.G.state t)) i := by
    rw [normalizedTarget, nominal_pool]
    simp only [nominal, hi, ite_true]
    apply le_trans _ (le_max_left _ _)
    rw [le_sub_iff_add_le, le_div_iff₀ hd]
    dsimp only [newInput, oldInput, denominator]
    nlinarith only [hS, hR]
  have he := (abs_le.mp (P.target_error ht i)).1
  linarith

theorem Path.old_target_after {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8)
    (hS : 1 / 10 ≤ newTotal (P.G.state t))
    (hR : oldTotal (P.G.state t) ≤ 758 / 1000) (i : Fin 7) (hi : 5 ≤ i.val) :
    P.G.target i t ≤ 3 / 20 := by
  have hn := P.totals_nonneg t
  have hd := denominator_positive hn.1 hn.2
  have hg : normalizedTarget (1 / 10) (1 / 20) (nominal (P.G.state t)) i ≤
      149 / 1000 := by
    rw [normalizedTarget, nominal_pool]
    simp only [nominal, not_lt.mpr hi, ite_false]
    apply max_le _ (by norm_num)
    rw [sub_le_iff_le_add, div_le_iff₀ hd]
    dsimp only [newInput, oldInput, denominator]
    nlinarith only [hS, hR]
  have he := (abs_le.mp (P.target_error ht i)).2
  linarith

end
end MindFormal.A630MenuSearch.Launch
