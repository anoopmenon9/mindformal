import MindFormal.Tools.A617Judgment.EpisodeProbabilityUnits
import MindFormal.Tools.A617Judgment.EpisodePulseCoefficients
set_option linter.style.header false

/-! The background and finite association errors are charged for each
nonnegative old/new coefficient in the same fixed cardinal unit. -/
namespace MindFormal.A617Judgment.Episodes
noncomputable section

theorem pulse_fixed_unit_error {A c σ d δ u v Ga Gb p q x E : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hσ : 0 < σ) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hGa : |Ga - (c * p + d)| ≤ δ) (hGb : |Gb - (c * q + d)| ≤ δ)
    (hread : |x - (A * Ga / (2 * σ) * u + A * Gb / (2 * σ) * v)| ≤ E) :
    |x/probabilityUnit A c σ-(p*u+q*v)| ≤
      (u+v)*(d+δ)/c+E/probabilityUnit A c σ := by
  let s := probabilityUnit A c σ
  have hs : 0 < s := by dsimp [s,probabilityUnit]; positivity
  have hentry {w r : ℝ} (hw : |w-(c*r+d)| ≤ δ) : |w/c-r| ≤ (d+δ)/c := by
    have htri := abs_sub_le w (c*r+d) (c*r)
    simp only [add_sub_cancel_left,abs_of_nonneg hd] at htri
    have he : w/c-r=(w-c*r)/c := by field_simp
    rw [he,abs_div,abs_of_pos hc]
    exact div_le_div_of_nonneg_right (by linarith : |w-c*r| ≤ d+δ) hc.le
  have hlinear : |(Ga/c*u+Gb/c*v)-(p*u+q*v)| ≤ (u+v)*(d+δ)/c := by
    have he : (Ga/c*u+Gb/c*v)-(p*u+q*v)=(Ga/c-p)*u+(Gb/c-q)*v := by ring
    rw [he]
    have ha : |(Ga/c-p)*u| ≤ (d+δ)/c*u := by
      rw [abs_mul,abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_right (hentry hGa) hu
    have hb : |(Gb/c-q)*v| ≤ (d+δ)/c*v := by
      rw [abs_mul,abs_of_nonneg hv]
      exact mul_le_mul_of_nonneg_right (hentry hGb) hv
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have hre : |x/s-(Ga/c*u+Gb/c*v)| ≤ E/s := by
    have he : x/s-(Ga/c*u+Gb/c*v)=(x-(A*Ga/(2*σ)*u+A*Gb/(2*σ)*v))/s := by
      dsimp [s,probabilityUnit]
      field_simp
    rw [he,abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right hread hs.le
  exact (abs_sub_le _ (Ga/c*u+Gb/c*v) _).trans
    ((add_le_add hre hlinear).trans_eq (by ring))

end
end MindFormal.A617Judgment.Episodes
