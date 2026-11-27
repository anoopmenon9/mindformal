import Mathlib
set_option linter.style.header false

namespace MindFormal.RetellingSeparation
noncomputable section
open Set

/-- Continuous state bounds on a strict native prefix also hold at its
release. This does not identify the new pulse at that endpoint. -/
theorem closed_prefix_le {f : ℝ → ℝ} (hc : Continuous f) {H b : ℝ} (hH : 0 < H)
    (hb : ∀ t ∈ Ico (0 : ℝ) H, f t ≤ b) : ∀ t ∈ Icc (0:ℝ) H, f t ≤ b := by
  have hs : IsClosed {t | f t ≤ b} := isClosed_le hc continuous_const
  have hh := closure_minimal (show Ico (0:ℝ) H ⊆ {t | f t ≤ b} from hb) hs
  rw [closure_Ico hH.ne] at hh
  exact hh

end
end MindFormal.RetellingSeparation
