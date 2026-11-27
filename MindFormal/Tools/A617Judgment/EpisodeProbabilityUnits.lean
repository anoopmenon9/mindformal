import Mathlib
set_option linter.style.header false

/-! The fixed cardinal unit and the complete denominator/cutoff bill in
NC2 P3 and PN1 A4. These lemmas are applied to the proved native enclosure. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section

def probabilityUnit (a c σ : ℝ) : ℝ := a*c/(2*σ)

theorem clipped_share_error {y g : ℝ} (hy : 0 ≤ y) (hg : 0 ≤ g) :
    |max (y-g) 0-y| ≤ g := by
  have hlo := le_max_left (y-g) 0
  have hhi : max (y-g) 0 ≤ y := max_le (by linarith) hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem denominator_error {a σ w wmax B : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ) (hw : 0 ≤ w) (hwmax : w ≤ wmax) (hB : 0 ≤ B) :
    |a*w/(2*σ+B)-a*w/(2*σ)| ≤ a*wmax*B/(4*σ^2) := by
  have hσ2 : 0 < 2*σ := by positivity
  have hσB : 0 < 2*σ+B := by positivity
  have hden : 0 < 2*σ*(2*σ+B) := mul_pos hσ2 hσB
  have hden' : 0 < 4*σ^2 := by positivity
  have hmax : 0 ≤ wmax := hw.trans hwmax
  have heq : a*w/(2*σ)-a*w/(2*σ+B) = a*w*B/(2*σ*(2*σ+B)) := by
    field_simp
    ring
  rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
  calc
    a*w*B/(2*σ*(2*σ+B)) ≤ a*wmax*B/(2*σ*(2*σ+B)) := by gcongr
    _ ≤ a*wmax*B/(4*σ^2) := by
      apply div_le_div_of_nonneg_left (by positivity) hden'
      nlinarith [mul_nonneg hσ.le hB]

theorem fixed_unit_error {a σ c d δ g B w wmax x p E : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hc : 0 < c) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hB : 0 ≤ B) (hw : 0 ≤ w) (hwmax : w ≤ wmax)
    (hδ : |w - (c * p + d)| ≤ δ)
    (hread : |x - max (a * w / (2 * σ + B) - g) 0| ≤ E) :
    |x/probabilityUnit a c σ-p| ≤ d/c+δ/c+
      (a*wmax*B/(4*σ^2)+g+E)/probabilityUnit a c σ := by
  let s := probabilityUnit a c σ
  have hs : 0 < s := by dsimp [s,probabilityUnit]; positivity
  have hscale : 0 ≤ a/(2*σ) := by positivity
  have hlin : |w-c*p| ≤ δ+d := by
    have hh := abs_sub_le w (c*p+d) (c*p)
    simp only [add_sub_cancel_left,abs_of_nonneg hd] at hh
    linarith
  have heq : a*w/(2*σ)-s*p = a/(2*σ)*(w-c*p) := by
    dsimp [s,probabilityUnit]
    ring
  have hlead : |a*w/(2*σ)-s*p| ≤ s*((δ+d)/c) := by
    rw [heq,abs_mul,abs_of_nonneg hscale]
    apply (mul_le_mul_of_nonneg_left hlin hscale).trans_eq
    dsimp [s,probabilityUnit]
    field_simp
  have hclip := clipped_share_error (show 0 ≤ a*w/(2*σ+B) by positivity) hg
  have hden := denominator_error ha.le hσ hw hwmax hB
  have h1 := abs_sub_le x (max (a*w/(2*σ+B)-g) 0) (s*p)
  have h2 := abs_sub_le (max (a*w/(2*σ+B)-g) 0) (a*w/(2*σ+B)) (s*p)
  have h3 := abs_sub_le (a*w/(2*σ+B)) (a*w/(2*σ)) (s*p)
  have htotal : |x-s*p| ≤ E+g+a*wmax*B/(4*σ^2)+s*((δ+d)/c) := by
    linarith
  have hdiv : |x/s-p| = |x-s*p|/s := by
    have hh : x/s-p = (x-s*p)/s := by field_simp
    rw [hh,abs_div,abs_of_pos hs]
  change |x/s-p| ≤ d/c+δ/c+(a*wmax*B/(4*σ^2)+g+E)/s
  rw [hdiv]
  apply (div_le_iff₀ hs).mpr
  apply htotal.trans_eq
  field_simp
  ring

end
end MindFormal.A617Judgment.Episodes
