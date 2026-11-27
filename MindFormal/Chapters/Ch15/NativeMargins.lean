import MindFormal.Chapters.Ch15.NativeTube
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal

/-- TX1's full first-search window, including an arbitrary retained slot.
Only reference enclosures and margins are supplied; native qualification,
earliest time and winning mark are derived. -/
theorem native_window_enclosure {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H : ℝ} (S : NativeSearch guard score release H)
    (refGuard refScore guardError scoreError : ℝ → Fin N → ℝ)
    (w : Fin N) {d L U : ℝ} (hd : d ≤ release) (hLU : L ≤ U)
    (hr : release ≤ U) (hU : U ≤ H)
    (hg : ∀ t ∈ Icc (min d L) U, ∀ j, |guard t j - refGuard t j| ≤ guardError t j)
    (hs : ∀ t ∈ Icc L U, ∀ j, |score t j - refScore t j| ≤ scoreError t j)
    (before : ∀ t ∈ Ico d L, ∀ j, refGuard t j + guardError t j < 0)
    (qualifies : guardError U w ≤ refGuard U w)
    (dominates : ∀ t ∈ Icc L U, ∀ j, j ≠ w →
      guardError t w ≤ refGuard t w ∧
      refScore t j + scoreError t j < refScore t w - scoreError t w) :
    ∃ t ∈ Icc L U, S.event = some (t,w) := by
  apply native_first_certificate S w hr hU
  · intro t hrt ht j
    have he := (abs_le.mp (hg t
      ⟨(min_le_left d L).trans (hd.trans hrt), ht.le.trans hLU⟩ j)).2
    have hb := before t ⟨hd.trans hrt, ht⟩ j
    linarith
  · have he := (abs_le.mp (hg U
      ⟨(min_le_left d L).trans (hd.trans hr), le_rfl⟩ w)).1
    linarith
  · intro t ht j hj _
    have hdw := dominates t ht j hj
    have hgw := (abs_le.mp (hg t ⟨(min_le_right d L).trans ht.1, ht.2⟩ w)).1
    have hsj := (abs_le.mp (hs t ht j)).2
    have hsw := (abs_le.mp (hs t ht w)).1
    exact ⟨by linarith [hdw.1], by linarith [hdw.2]⟩

end
end MindFormal.Transactions
