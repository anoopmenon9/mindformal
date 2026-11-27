import MindFormal.Chapters.Ch13.DescribedCash
import MindFormal.Tools.A617Choice.Cash
import MindTag

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set DescribedChoice

/-- The complete DW5.9 inverse and interval assertions. These concern the
independently calibrated amount comparator; native decoding and repeated
history errors are paid separately by result_16_25_11_L621. -/
structure CashInverseClaims : Prop where
  inverse : ∀ (F residual : ℝ → ℝ) (sign Q : ℝ) (amounts : Set ℝ),
    StrictMonoOn (completeComparator F residual sign) amounts →
    Q ∈ completeComparator F residual sign '' amounts →
    ∃ root ∈ amounts, completeComparator F residual sign root = Q ∧
      ∀ m ∈ amounts,
        (completeComparator F residual sign m = Q ↔ m = root) ∧
        (root < m ↔ Q < completeComparator F residual sign m) ∧
        (m < root ↔ completeComparator F residual sign m < Q)
  interval : ∀ (F residual : ℝ → ℝ) (sign Q : ℝ) (amounts : Set ℝ)
    (e lo hi : ℝ), 0 ≤ e →
    (∀ m ∈ amounts, m < lo → completeComparator F residual sign m < Q - e) →
    (∀ m ∈ amounts, hi < m → Q + e < completeComparator F residual sign m) →
    ∀ m ∈ amounts, |completeComparator F residual sign m - Q| ≤ e → m ∈ Icc lo hi
  zeroResidual : ∀ A P D h w : ℝ, 0 < A → 0 < P → 0 < D → 0 ≤ h →
    w ∈ Icc (0 : ℝ) 1 →
    P * (w * Prospect.branch A P D h) / (A - D * (w * Prospect.branch A P D h)) =
      rationalCash P D w h ∧ rationalCash P D w h ∈ Icc (0 : ℝ) h
  fourfold : ∀ P D w p h : ℝ, 0 < P → 0 < D → 0 < h →
    w ∈ Icc (0 : ℝ) 1 → p ∈ Icc (0 : ℝ) 1 →
    (p * h < rationalCash P D w h ↔ cashThreshold P D p h < w) ∧
    (rationalCash P D w h < p * h ↔ w < cashThreshold P D p h) ∧
    (-rationalCash P D w h < -(p * h) ↔ cashThreshold P D p h < w) ∧
    (-(p * h) < -rationalCash P D w h ↔ w < cashThreshold P D p h)
  constantShift : ∀ A P D Q sign d₀ root : ℝ,
    0 < A → 0 < P → 0 < D → 0 ≤ root →
    completeComparator (Prospect.branch A P D) (fun _ ↦ d₀) sign root = Q →
    0 < A - D * (Q + sign * d₀) ∧ root = P * (Q + sign * d₀) / (A - D * (Q + sign * d₀))
  nonzeroLower : ∀ A P D p h z : ℝ, 0 < A → 0 < P → 0 < D →
    0 ≤ z → z < h → p ∈ Icc (0 : ℝ) 1 →
    (Prospect.branch A P D (p * h + (1 - p) * z) - Prospect.branch A P D z) /
      (Prospect.branch A P D h - Prospect.branch A P D z) =
        p * (P + D * h) / (P + D * (p * h + (1 - p) * z))

/-- 16.25.10, full DW5.9. A strictly monotone complete comparator and
represented-range membership give its unique inverse and strict sides.
Its amount-dependent residual is retained. Without that inverse, the
certified outer interval contains every possible root or unresolved
amount; multiple interior roots are permitted. The rational zero-residual
branch includes both endpoint weights, the amount bracket and all four
signed comparisons with the mean. A constant residual has the shifted
rational inverse only at an actual represented root with positive
denominator; no such formula is asserted for a varying residual. The
nonzero lower-outcome threshold is cumulative and uses the same full
curve, without identifying its coefficient with a separate complement
question. This is the conditional calibrated comparator calculation,
not acquisition, an unbracketed point report, or a universal native act. -/
@[clause "16.25" 10]
theorem result_16_25_10_L621 : CashInverseClaims where
  inverse := fun F residual sign Q amounts ↦
    (complete_inverse_interval F residual sign Q amounts).1
  interval := fun F residual sign Q amounts ↦
    (complete_inverse_interval F residual sign Q amounts).2
  zeroResidual := fun _ _ _ _ _ ↦ cash_zero_low
  fourfold := fun _ _ _ _ _ ↦ cash_signs
  constantShift := by
    intro A P D Q sign d₀ root hA hP hD hr he
    have hroot : Prospect.branch A P D root = Q + sign * d₀ := by
      unfold completeComparator at he
      linarith
    have hden : 0 < A - D * (Q + sign * d₀) := by
      rw [ ← hroot]
      exact rational_shift_positive hA hP hD hr
    exact ⟨hden, rational_inverse (by positivity : P + D * root ≠ 0) hden.ne' hroot⟩
  nonzeroLower := fun _ _ _ _ _ _ ↦ nonzero_lower_threshold

end
end MindFormal.A617Choice
