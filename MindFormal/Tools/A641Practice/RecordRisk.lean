import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open MeasureTheory
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

def recordPosterior {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Y : Ω →₂[μ] ℝ) : Ω →₂[μ] ℝ :=
  condExpL2 ℝ ℝ hm Y
def recordRisk (Y read : Ω →₂[μ] ℝ) : ℝ := ‖Y-read‖^2
def informationRisk {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Y : Ω →₂[μ] ℝ) : ℝ :=
  recordRisk Y (recordPosterior hm Y)
def executionRisk {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Y read : Ω →₂[μ] ℝ) : ℝ :=
  recordRisk (recordPosterior hm Y) read

/-- Projection onto precisely the declared usable record. The read's
randomness must be in this record; an independent randomization can be
included without changing its posterior. -/
theorem record_risk_decomposition {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (Y read : Ω →₂[μ] ℝ) (hr : AEStronglyMeasurable[m] read μ) :
    recordRisk Y read=informationRisk hm Y+executionRisk hm Y read := by
  let P := recordPosterior hm Y
  have hp : AEStronglyMeasurable[m] P μ := aestronglyMeasurable_condExpL2 hm Y
  have hP : inner ℝ P P=inner ℝ Y P := inner_condExpL2_eq_inner_fun hm Y P hp
  have hR : inner ℝ P read=inner ℝ Y read := inner_condExpL2_eq_inner_fun hm Y read hr
  have ho : inner ℝ (Y-P) (P-read)=0 := by
    simp only [inner_sub_left,inner_sub_right]
    rw [hP,hR]
    ring
  have h := norm_add_sq_real (Y-P) (P-read)
  rw [ho,mul_zero,add_zero,sub_add_sub_cancel] at h
  exact h

theorem information_risk_identity {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (Y : Ω →₂[μ] ℝ) : informationRisk hm Y=‖Y‖^2-‖recordPosterior hm Y‖^2 := by
  let P := recordPosterior hm Y
  have hp : AEStronglyMeasurable[m] P μ := aestronglyMeasurable_condExpL2 hm Y
  have hP : inner ℝ P P=inner ℝ Y P := inner_condExpL2_eq_inner_fun hm Y P hp
  have h := norm_sub_sq_real Y P
  rw [← hP,real_inner_self_eq_norm_sq] at h
  dsimp only [informationRisk,recordRisk]
  change ‖Y-P‖^2=‖Y‖^2-‖P‖^2
  linarith

theorem risk_improves_iff {m₁ m₂ : MeasurableSpace Ω} (h₁ : m₁ ≤ m₀) (h₂ : m₂ ≤ m₀)
    (Y read₁ read₂ : Ω →₂[μ] ℝ) (hr₁ : AEStronglyMeasurable[m₁] read₁ μ)
    (hr₂ : AEStronglyMeasurable[m₂] read₂ μ) :
    recordRisk Y read₂ < recordRisk Y read₁ ↔
      informationRisk h₁ Y-informationRisk h₂ Y > executionRisk h₂ Y read₂-executionRisk h₁ Y read₁ := by
  rw [record_risk_decomposition h₁ Y read₁ hr₁,record_risk_decomposition h₂ Y read₂ hr₂]
  constructor <;> intro h <;> linarith

end
end MindFormal.A641Practice
