import MindFormal.Tools.CompanionTransactions.FirstCrossing
import MindFormal.Equations.NativeCompletion
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Filter
open scoped Topology

/-- 17.2.2. In a calibrated smooth deterministic native comparison,
the selected first winner stays the same on a neighborhood and its time
is stable (continuous). All guards start strictly below their bars; native
earliestness and rival/priority conditions are retained by each search.
Transversality then DERIVES differentiability and the implicit price
derivative. A bare later root, tangency, release jump or changed winner is
not covered. No differentiability of the selected time is assumed. -/
@[clause "17.2" 2]
theorem result_17_2_2 {N : ℕ} (score : ℝ → ℝ → Fin N → ℝ)
    (release : ℝ → ℝ) (H bar : ℝ)
    (S : ∀ p, NativeSearch (fun t j ↦ score p t j - bar) (score p) (release p) H)
    (first : ℝ → ℝ) (w : Fin N) (p₀ : ℝ)
    (winner : ∀ᶠ p in 𝓝 p₀, (S p).event = some (first p, w))
    (earlier : ∀ᶠ p in 𝓝 p₀, ∀ j, score p (release p) j < bar)
    (stable : ContinuousAt first p₀)
    (L : ℝ × ℝ →L[ℝ] ℝ)
    (smooth : HasStrictFDerivAt (fun z : ℝ × ℝ ↦ score z.1 z.2 w - bar)
      L (p₀, first p₀)) (transverse : L (0, 1) ≠ 0) :
    HasDerivAt first (-L (1, 0) / L (0, 1)) p₀ := by
  have roots : ∀ᶠ p in 𝓝 p₀, score p (first p) w - bar = 0 := by
    filter_upwards [winner, earlier] with p hw he
    exact sub_eq_zero.mpr (native_action_contact (S p) w hw he).1
  have zero := roots.self_of_nhds
  apply stable_root_derivative _ L p₀ (first p₀) first smooth transverse rfl stable
  simpa only [zero] using roots

end
end MindFormal.CompanionTransactions
