import MindFormal.Chapters.Ch18.Capacity
set_option linter.style.header false

namespace MindFormal.LoadRegions
noncomputable section

/-- The held ReLU chain at its one common measured or solved pool:
γ = Wchain/P. Only this deterministic comparison is recursively defined. -/
def chain (γ g x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | d + 1 => max (γ * chain γ g x₀ d - g) 0

/-- A clipped member contributes no support to any subsequent member. -/
theorem clip_chain {γ g : ℝ} (hγ : 0 ≤ γ) (hg : 0 ≤ g) (a : ℝ) :
    max (γ * max a 0 - g) 0 = max (γ * a - g) 0 := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
  · have ha' : a ≤ 0 := (le_of_not_ge ha)
    rw [max_eq_right ha', mul_zero, max_eq_right (by linarith),
      max_eq_right (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hγ ha'])]

/-- RM1.17b: the finite geometric closed form, including all clipped
branches. For γ > 1 this is still exact, without a decaying-depth claim. -/
theorem chain_closed {γ g x₀ : ℝ} (hγ : 0 ≤ γ) (hg : 0 ≤ g) (hx : 0 ≤ x₀)
    (hne : γ ≠ 1) (d : ℕ) :
    chain γ g x₀ d =
      max (γ ^ d * (x₀ + g / (1 - γ)) - g / (1 - γ)) 0 := by
  have hd : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  induction d with
  | zero => simp [chain, hx]
  | succ d ih =>
    rw [chain, ih, clip_chain hγ hg, pow_succ]
    congr 1
    field_simp
    ring

/-- RM1.17b at γ = 1: one activity offset is lost at each link. -/
theorem chain_one {g x₀ : ℝ} (hg : 0 ≤ g) (hx : 0 ≤ x₀) (d : ℕ) :
    chain 1 g x₀ d = max (x₀ - d * g) 0 := by
  induction d with
  | zero => simp [chain, hx]
  | succ d ih =>
    rw [chain, ih, clip_chain (by norm_num) hg]
    congr 1
    push_cast
    ring

/-- After a clipped zero, every later member of the same held chain
is zero, at any positive or supercritical link ratio. -/
theorem chain_zero_tail {γ g x₀ : ℝ} (hg : 0 ≤ g) (d k : ℕ)
    (zero : chain γ g x₀ d = 0) : chain γ g x₀ (d + k) = 0 := by
  induction k with
  | zero => simpa using zero
  | succ k ih => simp [chain, ih, max_eq_right (neg_nonpos.mpr hg)]

/-- RM1.17b's exact depth condition for 0 < γ < 1. A positive
required activity removes the clipped branch. The formula also covers an
insufficient root by giving no nonnegative admissible depth. -/
theorem chain_depth_iff {γ g x₀ need : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hg : 0 ≤ g) (hx : 0 ≤ x₀) (hn : 0 < need)
    (hstart : 0 < x₀ + g / (1 - γ)) (d : ℕ) :
    need ≤ chain γ g x₀ d ↔
      (d : ℝ) ≤ Real.log ((need + g / (1 - γ)) / (x₀ + g / (1 - γ))) / Real.log γ := by
  have hden : 0 < 1 - γ := sub_pos.mpr hγ1
  have hnum : 0 < need + g / (1 - γ) := add_pos_of_pos_of_nonneg hn (div_nonneg hg hden.le)
  have hlog : Real.log γ < 0 := Real.log_neg hγ hγ1
  rw [chain_closed hγ.le hg hx hγ1.ne, le_max_iff]
  simp only [not_le_of_gt hn, or_false, le_sub_iff_add_le]
  rw [← div_le_iff₀ hstart, ← Real.log_le_log_iff (div_pos hnum hstart) (pow_pos hγ d),
    Real.log_pow, le_div_iff_of_neg hlog]

/-- The declared finite chain length caps the exact logarithmic depth
condition. The entry's root already meets the positive required activity. -/
theorem finite_chain_depth_iff {γ g x₀ need : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hg : 0 ≤ g) (hn : 0 < need)
    (root : need ≤ x₀) (length d : ℕ) :
    (d ≤ length ∧ need ≤ chain γ g x₀ d) ↔
      d ≤ length ∧ (d : ℝ) ≤
        Real.log ((need + g / (1 - γ)) / (x₀ + g / (1 - γ))) / Real.log γ := by
  rw [chain_depth_iff hγ hγ1 hg (hn.le.trans root) hn
    (add_pos_of_pos_of_nonneg (hn.trans_le root) (div_nonneg hg (sub_pos.mpr hγ1).le))]

/-- The γ = 1 depth condition, including the finite length cap. -/
theorem finite_chain_one_iff {g x₀ need : ℝ} (hg : 0 < g) (hx : 0 ≤ x₀)
    (hn : 0 < need) (length d : ℕ) :
    (d ≤ length ∧ need ≤ chain 1 g x₀ d) ↔
      d ≤ length ∧ (d : ℝ) ≤ (x₀ - need) / g := by
  rw [chain_one hg.le hx, le_max_iff]
  simp only [not_le_of_gt hn, or_false]
  rw [le_div_iff₀ hg]
  constructor <;> rintro ⟨hd,h⟩ <;> exact ⟨hd,by linarith⟩

end
end MindFormal.LoadRegions
