import MindFormal.Tools.DescriptionWeightsAlgebra.Affine
set_option linter.style.header false

namespace MindFormal.DescriptionWeightsAlgebra
noncomputable section

/-- Endpoints are calibrated in their own cue protocol; the interior alone
has the specified affine field. There is no continuity premise at the ends. -/
theorem endpoint_increments (w : ℝ → ℝ) {A B ε p : ℝ}
    (hend : w 0 = 0 ∧ w 1 = 1)
    (hint : ∀ t : ℝ, 0 < t → t < 1 → w t = A + B * t)
    (hA : 0 < A) (hA1 : A < 1 - B)
    (hε : 0 < ε) (hp : 0 < p) (hpε : p + ε < 1) :
    w ε - w 0 = A + B * ε ∧
    w (p + ε) - w p = B * ε ∧
    w 1 - w (1 - ε) = 1 - A - B + B * ε ∧
    (w ε - w 0) - (w (p + ε) - w p) = A ∧
    (w 1 - w (1 - ε)) - (w (p + ε) - w p) = 1 - A - B ∧
    w (p + ε) - w p < w ε - w 0 ∧
    w (p + ε) - w p < w 1 - w (1 - ε) ∧
    (w ε - w 0 < w 1 - w (1 - ε) ↔ w p + w (1 - p) < 1) := by
  have hε1 : ε < 1 := by linarith
  have hp1 : p < 1 := by linarith
  rw [hend.1, hend.2, hint ε hε hε1, hint p hp hp1,
    hint (p + ε) (by linarith) hpε, hint (1 - ε) (by linarith) (by linarith),
    hint (1 - p) (by linarith) (by linarith)]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by linarith, by linarith, ?_⟩
  constructor <;> intro h <;> linarith

theorem outside_thresholds {χ g P d H p : ℝ}
    (hχ : 0 < χ) (hg : 0 < g) (hP : 0 < P) (hd : 0 < d)
    (hH : 0 ≤ H) (hcap : 2 * g + χ < 1)
    (ha : 0 ≤ intercept χ g P (2 * d + H) d + slope P (2 * d + H) * p)
    (hb : 0 ≤ intercept χ g P (2 * d + H) d + slope P (2 * d + H) * (1 - p)) :
    (max (intercept χ g P (2 * d + H) d + slope P (2 * d + H) * p) 0 +
      max (intercept χ g P (2 * d + H) d + slope P (2 * d + H) * (1 - p)) 0 < 1 ↔
      2 * d * (1 - 2 * g - χ) / (2 * g + χ) < H) ∧
    (crossing χ g (2 * d + H) d < 1 / 3 ↔ d / (g + χ / 3) - 2 * d < H) ∧
    (0 < intercept χ g P (2 * d + H) d ↔ H < d / g - 2 * d) ∧
    d / (g + χ / 3) - 2 * d < d / g - 2 * d ∧
    (∃ H' : ℝ, 0 < H' ∧ d / (g + χ / 3) - 2 * d < H' ∧ H' < d / g - 2 * d) ∧
    (∀ q : ℝ,
      0 ≤ intercept χ g P (2 * d) d + slope P (2 * d) * q →
      0 ≤ intercept χ g P (2 * d) d + slope P (2 * d) * (1 - q) →
      1 < max (intercept χ g P (2 * d) d + slope P (2 * d) * q) 0 +
        max (intercept χ g P (2 * d) d + slope P (2 * d) * (1 - q)) 0) := by
  have hK : 0 < 2 * d + H := by positivity
  have hPK : 0 < P + (2 * d + H) := by positivity
  have hden : 0 < χ * (P + (2 * d + H)) := mul_pos hχ hPK
  have hbase : 0 < 2 * g + χ := by positivity
  have hthird : 0 < g + χ / 3 := by positivity
  have hgap : d / (g + χ / 3) < d / g :=
    div_lt_div_of_pos_left hd hg (by linarith)
  have hu : 0 < d / g - 2 * d := by
    rw [sub_pos, lt_div_iff₀ hg]
    nlinarith
  have hrange : max 0 (d / (g + χ / 3) - 2 * d) < d / g - 2 * d :=
    max_lt hu (by linarith)
  have hcomp := complement_affine hχ.ne' hPK.ne' ha hb
  refine ⟨?_, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [hcomp.1]
    have he := hcomp.2
    have ht : 2 * intercept χ g P (2 * d + H) d + slope P (2 * d + H) < 1 ↔
        0 < ((2 * g + χ) * (2 * d + H) - 2 * d) / (χ * (P + (2 * d + H))) := by
      rw [← he]
      constructor <;> intro h <;> linarith
    rw [ht, div_pos_iff_of_pos_right hden, div_lt_iff₀ hbase]
    constructor <;> intro h <;> nlinarith
  · unfold crossing
    rw [div_lt_iff₀ hχ]
    have ht : d / (2 * d + H) - g < (1 / 3 : ℝ) * χ ↔
        d / (2 * d + H) < g + χ / 3 := by constructor <;> intro h <;> linarith
    rw [ht, div_lt_iff₀ hK, sub_lt_iff_lt_add, div_lt_iff₀ hthird]
    constructor <;> intro h <;> nlinarith
  · unfold intercept
    rw [div_pos_iff_of_pos_right hden]
    conv_rhs => rw [lt_sub_iff_add_lt, lt_div_iff₀ hg]
    constructor <;> intro h <;> nlinarith
  · obtain ⟨x, hx, hx'⟩ := exists_between hrange
    exact ⟨x, lt_of_le_of_lt (le_max_left _ _) hx,
      lt_of_le_of_lt (le_max_right _ _) hx, hx'⟩
  · intro q hqa hqb
    have ht := complement_affine hχ.ne' (by positivity : P + 2 * d ≠ 0) hqa hqb
    rw [ht.1]
    have hn : ((2 * g + χ) * (2 * d) - 2 * d) / (χ * (P + 2 * d)) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    rw [← ht.2] at hn
    linarith

end
end MindFormal.DescriptionWeightsAlgebra
