import MindFormal.Example.A695LearningValue.LargeSymmetry
import MindFormal.Example.A695LearningValue.NeutralNonIdentification

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.Large
noncomputable section
open Set MeasureTheory Filter ValueWitnesses.NeutralFocus
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem contrast_bounds (eps : ℝ) (winner other : Fin 2) (a : ℝ≥0)
    (ha : (a : ℝ) ≤ 1) (hzero : a = 0 → winner = 0) (hne : other ≠ winner) :
    499/100 < contrast eps winner other a settledAt ∧
      contrast eps winner other a settledAt < 501/100 := by
  have hw := abs_le.mp (post_move eps winner a ha hzero other hne
    (show switchTime ≤ settledAt by dsimp [settledAt]; linarith)
    (show settledAt ≤ switchTime + 2 from le_rfl) winner)
  have ho := abs_le.mp (post_move eps winner a ha hzero other hne
    (show switchTime ≤ settledAt by dsimp [settledAt]; linarith)
    (show settledAt ≤ switchTime + 2 from le_rfl) other)
  have hs := at_switch eps winner a ha hzero other hne
  have hv := initial_value_window eps winner a ha winner
  dsimp only [contrast]
  rw [hs.1] at hw
  rw [hs.2] at ho
  constructor <;> linarith

def largeDelta (eps : ℝ) : ℝ := contrast eps 0 1 Neutral.pairStart settledAt

theorem largeDelta_bounds (eps : ℝ) : 499/100 < largeDelta eps ∧ largeDelta eps < 501/100 :=
  contrast_bounds eps 0 1 Neutral.pairStart
    (Neutral.pairStart_bound.trans (by norm_num)) (fun _ ↦ rfl) (by decide)

theorem pair_limits (eps : ℝ) :
    Tendsto (v eps 0 Neutral.pairStart 0) atTop (𝓝 (5+largeDelta eps/2)) ∧
    Tendsto (v eps 0 Neutral.pairStart 1) atTop (𝓝 (5-largeDelta eps/2)) ∧
    Tendsto (v eps 1 Neutral.pairStart 0) atTop (𝓝 (5-largeDelta eps/2)) ∧
    Tendsto (v eps 1 Neutral.pairStart 1) atTop (𝓝 (5+largeDelta eps/2)) := by
  have h0 := value_limits eps 0 1 Neutral.pairStart
    (Neutral.pairStart_bound.trans (by norm_num)) (by decide)
  have h1 := value_limits eps 1 0 Neutral.pairStart
    (Neutral.pairStart_bound.trans (by norm_num)) (by decide)
  have he := swapped_contrast eps Neutral.pairStart
    (Neutral.pairStart_bound.trans (by norm_num))
    Neutral.pairStart_pos settledAt_pos.le
  rw [he] at h1
  exact ⟨h0.1,h0.2,h1.2,h1.1⟩

theorem limit_coordinates (eps : ℝ) :
    |(5+largeDelta eps/2)-15/2| < 1/200 ∧
    |(5-largeDelta eps/2)-5/2| < 1/200 ∧
    499/100 < largeDelta eps ∧ (3/5)*(5+largeDelta eps/2) < largeDelta eps := by
  have hd := largeDelta_bounds eps
  rw [abs_lt,abs_lt]
  constructor
  · constructor <;> linarith
  constructor
  · constructor <;> linarith
  exact ⟨hd.1,by linarith⟩

end
end MindFormal.A695LearningValue.Large
