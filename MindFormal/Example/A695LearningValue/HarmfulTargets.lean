import MindFormal.Example.A695LearningValue.HarmfulPool
import MindFormal.Tools.A695LearningValue.PoolTaylor

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Harmful
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def deficitLinear (ρ : SmallPause) (t : ℝ) : ℝ :=
  -(13637/2000000) * t - (13/10000) * (ρ : ℝ)

theorem linear_rows (ρ : SmallPause) (t : ℝ) :
    rowLinear ρ 0 t = (297/4000) * t + (1/100) * (ρ : ℝ) ∧
    rowLinear ρ 1 t = (337/4000) * t - (1/100) * (ρ : ℝ) ∧
    rowLinear ρ 2 t = (21/40) * t := by
  rcases force_values with ⟨h00,h01,h02,h10,h11,h12⟩
  simp only [rowLinear,h00,h01,h02,h10,h11,h12]
  constructor
  · ring
  constructor <;> ring

theorem second_target_error (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : (ρ : ℝ) ≤ t) (ht2 : t < 2 * (ρ : ℝ)) :
    |target eps ρ 1 t - 3/20 - deficitLinear ρ t| ≤ 10 * (ρ : ℝ) ^ 2 := by
  have ht0 := ρ.property.1.le.trans ht
  have ht3 : t ≤ 3 * (ρ : ℝ) := by linarith [ρ.property.1]
  let B := 5 * w eps ρ 1 0 t - rowSum eps ρ t
  let B₀ := -(1049/4000) * t - (1/20) * (ρ : ℝ)
  have hrow0 := abs_le.mp (second_row_error eps ρ 0 0 ⟨ht,ht2.le⟩)
  have hrow1 := abs_le.mp (second_row_error eps ρ 1 0 ⟨ht,ht2.le⟩)
  have hrow2 := abs_le.mp (second_row_error eps ρ 2 0 ⟨ht,ht2.le⟩)
  rcases linear_rows ρ t with ⟨hl0,hl1,hl2⟩
  rw [hl0] at hrow0
  rw [hl1] at hrow1
  rw [hl2] at hrow2
  have hB : |B - B₀| ≤ 120 * (ρ : ℝ) ^ 2 := by
    rw [abs_le]
    dsimp [B,B₀,rowSum]
    constructor <;> nlinarith
  have hB₀ : |B₀| ≤ (ρ : ℝ) := by
    rw [abs_le]
    dsimp [B₀]
    constructor <;> linarith [ρ.property.1]
  have hS₀ : |Sx eps ρ t - 13/20| ≤ 9 * (ρ : ℝ) :=
    (Sx_limit_error eps ρ ht0).trans (by linarith)
  have hP : 5 ≤ phasePool eps ρ t ∧ phasePool eps ρ t ≤ 5 + 12 * (ρ : ℝ) :=
    ⟨(phase_pool_bounds eps ρ ht0 ht3).1,
      (phase_pool_bounds eps ρ ht0 ht3).2.trans (by linarith)⟩
  have hL : deficitLinear ρ t = (13/20) * B₀ / 25 := by
    dsimp [deficitLinear,B₀]
    ring
  rw [second_target_identity eps ρ ht ht2]
  exact pool_ratio_error ρ.property.1.le (Sx_bounds eps ρ ht0) hP hB hB₀ hS₀ hL

theorem second_off_first (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t < (ρ : ℝ)) : target eps ρ 1 t = 0 := by
  apply target_off eps ρ ht (by linarith [ρ.property.1]) 1 (by decide)
  rw [pulse_slot eps ρ 0 (by norm_num) (by simpa using ht) (by simpa using ht1)]
  norm_num [turn]

theorem second_off_last (eps : ℝ) (ρ : SmallPause) {t : ℝ}
    (ht : 2 * (ρ : ℝ) ≤ t) (ht1 : t < 3 * (ρ : ℝ)) : target eps ρ 1 t = 0 := by
  apply target_off eps ρ (by linarith [ρ.property.1]) ht1.le 1 (by decide)
  rw [pulse_slot eps ρ 2 (by norm_num) (by simpa using ht) (by norm_num; exact ht1)]
  norm_num [turn]

end
end MindFormal.A695LearningValue.Harmful
