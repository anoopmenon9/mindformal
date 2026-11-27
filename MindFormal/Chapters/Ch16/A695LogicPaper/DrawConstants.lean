import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNative

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section

/-- The density-length price used in the proof is exactly the printed
CRS.2 coefficient, including its positive physical standard deviation. -/
theorem gaussian_price_CRS2 (b : ℝ) {s : ℝ} (hs : 0<s) :
    2*b/Real.sqrt (2*Real.pi*s^2)=Real.sqrt (2/Real.pi)*b/s := by
  have hp : 0 ≤ 2*Real.pi := by positivity
  have hroot : Real.sqrt (2*Real.pi)≠0 := by positivity
  have hpi : Real.pi≠0 := Real.pi_pos.ne'
  have hc : (2/Real.sqrt (2*Real.pi))^2=2/Real.pi := by
    have hh := Real.sq_sqrt hp
    field_simp
    nlinarith
  have he : 2/Real.sqrt (2*Real.pi)=Real.sqrt (2/Real.pi) := by
    have h0 : 0 ≤ 2/Real.sqrt (2*Real.pi) := by positivity
    have h1 := Real.sqrt_nonneg (2/Real.pi)
    have h2 := Real.sq_sqrt (show 0 ≤ 2/Real.pi by positivity)
    nlinarith
  rw [Real.sqrt_mul hp,Real.sqrt_sq hs.le,← he]
  field_simp

theorem coupling_price_CRS2 (n : ℕ) (P : EnvelopeParameters n) {σs : ℝ}
    (hs : 0<σs) :
    couplingPrice n P σs=min 1 (drawPrice n P.K P.parameters.σ σs+
      Real.sqrt (2/Real.pi)*biasBound n P/bitScale P.parameters.ν σs) := by
  unfold couplingPrice
  rw [gaussian_price_CRS2 _ (bit_scale_pos
    (by linarith [P.parameters.ν_lower]) hs)]

end
end MindFormal.A695LogicPaper.PrivatePaper
