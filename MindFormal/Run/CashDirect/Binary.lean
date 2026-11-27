import MindFormal.Run.CashDirect.DelayedRace

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CashDirect
noncomputable section
open Set

/-- The finite instrument's no-gap branch: a deadline and a whole-window
enclosure force an enabled native act, without a pairwise preference margin.
NativeSearch retains its earliest-hit, current-score and priority rules. -/
def BinaryBridge (N : ℕ) : Prop :=
  ∀ (mask : Fin N → Bool) (bar ν D e a r H : ℝ)
    (targets needs : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (S : NativeSearch (fun t i ↦ if mask i then score t i-bar else -1) score r H),
  r ≤ a → a+D ≤ H →
  (∀ t, r ≤ t → t<a → ∀ i, mask i=true → score t i<bar) →
  (∀ t ∈ Icc a (a+D), ∀ i, mask i=true →
    |score t i-(referenceActivity ν (targets i) 0 (t-a)+bar-needs i)| ≤ e) →
  ∀ w, mask w=true → 0 ≤ D →
    needs w+e ≤ referenceActivity ν (targets w) 0 D →
    ∃ t ∈ Icc a (a+D), ∃ j, mask j=true ∧ S.event=some (t,j)

theorem binary_bridge (N : ℕ) : BinaryBridge N := delayed_binary

end
end MindFormal.CashDirect
