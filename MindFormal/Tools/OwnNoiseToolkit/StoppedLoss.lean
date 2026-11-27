import MindFormal.Tools.OwnNoiseToolkit.ACStieltjes
set_option linter.style.header false

/-! A time-stopped merely integrable loss has exactly the stopped forward
factor. This supplies absolute continuity without differentiating a random
stopping time or requiring a continuous loss density. -/
namespace MindFormal.OwnNoiseToolkit
noncomputable section
open Set MeasureTheory
open scoped NNReal

def cutLoss (loss : ℝ → ℝ) (r : ℝ≥0) : ℝ → ℝ := (Iic (r : ℝ)).indicator loss

theorem cutLoss_integrable (H : ℝ≥0) (loss : ℝ → ℝ)
    (hl : IntervalIntegrable loss volume 0 H) (r : ℝ≥0) :
    IntervalIntegrable (cutLoss loss r) volume 0 H :=
  ⟨hl.1.indicator measurableSet_Iic, hl.2.indicator measurableSet_Iic⟩

theorem integratedLoss_cutLoss (loss : ℝ → ℝ) (r t : ℝ≥0) :
    integratedLoss (cutLoss loss r) t = integratedLoss loss (min t r) := by
  unfold integratedLoss cutLoss
  by_cases h : r ≤ t
  · rw [min_eq_right (show (r : ℝ) ≤ t from h)]
    exact intervalIntegral.integral_indicator ⟨r.coe_nonneg, h⟩
  · rw [min_eq_left (show (t : ℝ) ≤ r from le_of_not_ge h)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    exact indicator_of_mem (show s ∈ Iic (r : ℝ) from
      hs.2.trans (show (t : ℝ) ≤ r from le_of_not_ge h)) loss

theorem integratedLossFactor_cutLoss (loss : ℝ → ℝ) (r t : ℝ≥0) :
    integratedLossFactor (cutLoss loss r) t = integratedLossFactor loss (min t r) := by
  unfold integratedLossFactor
  rw [integratedLoss_cutLoss]

theorem cutLoss_eq (loss : ℝ → ℝ) (r : ℝ≥0) {s : ℝ} (hs : s ≤ r) :
    cutLoss loss r s = loss s :=
  indicator_of_mem (show s ∈ Iic (r : ℝ) from hs) loss

end
end MindFormal.OwnNoiseToolkit
