import Mathlib

set_option linter.style.header false

namespace MindFormal.A695LearningValue
open Set Filter
open scoped Topology

/-- Finitely many strictly positive continuous reads retain their signs
on one closed positive-radius neighborhood of their respective centers. -/
theorem finite_positive_radius {E ι : Type*} [NormedAddCommGroup E] [Finite ι]
    (F : ι → E → ℝ) (center : ι → E) (hc : ∀ i, Continuous (F i))
    (hp : ∀ i, 0 < F i (center i)) {cap : ℝ} (hcap : 0 < cap) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ cap ∧
      ∀ i y, ‖y - center i‖ ≤ δ → 0 < F i y := by
  have he : ∀ᶠ e in 𝓝 (0 : E), ∀ i, 0 < F i (center i + e) := by
    apply Filter.eventually_all.mpr
    intro i
    have ho : IsOpen {e : E | 0 < F i (center i + e)} :=
      isOpen_lt continuous_const ((hc i).comp (continuous_const.add continuous_id))
    exact ho.mem_nhds (by simpa using hp i)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min cap (r / 2),lt_min hcap (half_pos hr),min_le_left _ _,?_⟩
  intro i y hy
  have hy' : y - center i ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hy.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have h := hball hy' i
  have heq : center i + (y - center i) = y := by abel
  rwa [heq] at h

end MindFormal.A695LearningValue
