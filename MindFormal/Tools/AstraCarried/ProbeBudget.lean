import Mathlib

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section

/-- Choose a genuinely positive rational learning gain after the finite
acquisition and probe constants have been fixed. This pays both the
preparation error and the full positive-gain continuation defect. -/
theorem finite_probe_budget {A X F H E R : ℝ}
    (hA : 0 < A) (hX : X < 3) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hE : 0 < E) (hR : 0 < R) :
    ∃ (δ b : ℝ) (m : ℚ), 0 < δ ∧ 0 < b ∧ 0 < m ∧ m ≤ 1 ∧
      X + δ/2 < 3 ∧ (m : ℝ)*A ≤ δ/2 ∧
      2 * (δ+b+(m : ℝ)*F*H) * E < R := by
  let q := min ((3-X)/2) (R/(16*E))
  have hq : 0 < q := lt_min (by linarith) (div_pos hR (by positivity))
  have hqX : q ≤ (3-X)/2 := min_le_left _ _
  have hqR : q * E ≤ R/16 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 16*E)).mp
      (min_le_right ((3-X)/2) (R/(16*E)))
    change q * (16*E) ≤ R at hh
    nlinarith
  have hFH : 0 < F*H+1 := by positivity
  let v := min 1 (min (q/(2*A)) (q/(F*H+1)))
  have hv : 0 < v := lt_min (by norm_num) (lt_min (div_pos hq (by positivity)) (div_pos hq hFH))
  obtain ⟨m, hm0, hmv⟩ := exists_rat_btwn hv
  have hm : 0 < m := by exact_mod_cast hm0
  have hm1R : (m : ℝ) < 1 := hmv.trans_le (min_le_left _ _)
  have hmA : (m : ℝ) < q/(2*A) := hmv.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hmF : (m : ℝ) < q/(F*H+1) := hmv.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hmA' := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp hmA
  have hmF' := (lt_div_iff₀ hFH).mp hmF
  refine ⟨q, q, m, hq, hq, hm, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast hm1R.le
  · linarith
  · linarith
  · have hf : (m : ℝ)*F*H < q := by nlinarith
    have hh := mul_lt_mul_of_pos_right hf hE
    nlinarith

end
end MindFormal.AstraCarried
