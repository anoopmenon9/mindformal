import MindFormal.Chapters.Ch13.ChoiceCurvature.Curves
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ChoiceCurvature
noncomputable section
open Set
open scoped BigOperators

def fullSeparable (Gs Gh a b d : ℝ) : ℝ := Gs - (a*Gh+b*Gs) + d
def reduced (Gs Gh a c d : ℝ) : ℝ := a*Gh-c*Gs+d
def fullCumulative (Gs Gh a b d : ℝ) : ℝ := Gs - (a*Gh+(b-a)*Gs) + d

/-- Residuals have the signs of the two intended winning comparisons. -/
theorem separable_interval {Gs Gh a b c dF dR : ℝ} (hs : 0 < Gs) (ha : 0 < a) :
    (0 < fullSeparable Gs Gh a b dF ∧ 0 < reduced Gs Gh a c dR) ↔
      (c-dR/Gs)/a < Gh/Gs ∧ Gh/Gs < (1-b+dF/Gs)/a := by
  rw [div_lt_div_iff₀ ha hs, div_lt_div_iff₀ hs ha]
  have hsR := div_mul_cancel₀ dR hs.ne'
  have hsF := div_mul_cancel₀ dF hs.ne'
  dsimp [fullSeparable, reduced]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith

theorem separable_nonempty {a b c : ℝ} (ha : 0 < a) :
    (∃ r : ℝ, c/a < r ∧ r < (1-b)/a) ↔ c+b < 1 := by
  have hb : c/a < (1-b)/a ↔ c+b < 1 := by
    rw [div_lt_div_iff_of_pos_right ha]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨r,hl,hu⟩
    exact hb.mp (hl.trans hu)
  · intro h
    exact exists_between (hb.mpr h)

theorem cumulative_interval {Gs Gh a b c dF dR : ℝ} (hs : 0 < Gs) (ha : 0 < a) :
    (0 < fullCumulative Gs Gh a b dF ∧ 0 < reduced Gs Gh a c dR) ↔
      (c-dR/Gs)/a < Gh/Gs ∧ Gh/Gs < 1+(1-b+dF/Gs)/a := by
  have he : 1+(1-b+dF/Gs)/a = (1-(b-a)+dF/Gs)/a := by
    apply (eq_div_iff ha.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    ring
  rw [he]
  exact separable_interval hs ha

theorem cumulative_nonempty {a b c : ℝ} (ha : 0 < a) :
    (∃ r : ℝ, c/a < r ∧ r < 1+(1-b)/a) ↔ c-a < 1-b := by
  have he : 1+(1-b)/a = (1-(b-a))/a := by
    apply (eq_div_iff ha.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    ring
  rw [he, separable_nonempty ha]
  constructor <;> intro h <;> linarith

theorem objective_control (Gs Gh : ℝ) (hs : 0 < Gs) :
    (34/100:ℝ)/(33/100) = (1-66/100)/(33/100) ∧
    ¬(0 < fullSeparable Gs Gh (33/100) (66/100) 0 ∧
      0 < reduced Gs Gh (33/100) (34/100) 0) := by
  constructor
  · norm_num
  · intro h
    have hh := (separable_interval hs (by norm_num : (0:ℝ) < 33/100)).mp h
    norm_num at hh
    linarith [hh.1, hh.2]

def cumulativeWeight (w : ℝ → ℝ) (tail : ℕ → ℝ) (j : ℕ) : ℝ :=
  w (tail j) - w (tail (j+1))

theorem cumulative_weights (w : ℝ → ℝ) (hw : MonotoneOn w (Icc 0 1))
    (hzero : w 0=0) (hone : w 1=1) (tail : ℕ → ℝ) (n : ℕ)
    (htail : ∀ j ≤ n, tail j ∈ Icc 0 1)
    (horder : ∀ j < n, tail (j+1) ≤ tail j)
    (hfirst : tail 0=1) (hlast : tail n=0) :
    (∀ j < n, 0 ≤ cumulativeWeight w tail j) ∧
      (∑ j ∈ Finset.range n, cumulativeWeight w tail j) = 1 := by
  constructor
  · intro j hj
    exact sub_nonneg.mpr (hw (htail (j+1) (by omega)) (htail j (by omega)) (horder j hj))
  · have telescope : ∀ m : ℕ,
        (∑ j ∈ Finset.range m, cumulativeWeight w tail j) = w (tail 0)-w (tail m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; dsimp [cumulativeWeight]; ring
    rw [telescope, hfirst, hlast, hone, hzero]
    norm_num

theorem affine_allais_conditions {J₀ J₁ : ℝ}
    (ha : 0 < J₀+J₁*(33/100)) :
    ((∃ r : ℝ, (J₀+J₁*(34/100))/(J₀+J₁*(33/100)) < r ∧
        r < (1-(J₀+J₁*(66/100)))/(J₀+J₁*(33/100))) ↔ 2*J₀+J₁ < 1) ∧
    ((∃ r : ℝ, (J₀+J₁*(34/100))/(J₀+J₁*(33/100)) < r ∧
        r < 1+(1-(J₀+J₁*(99/100)))/(J₀+J₁*(33/100))) ↔ J₀+J₁ < 1) := by
  rw [separable_nonempty ha, cumulative_nonempty ha]
  constructor <;> constructor <;> intro h <;> linarith

end
end MindFormal.ChoiceCurvature
