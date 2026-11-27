import MindFormal.Equations.NativeRecursion

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section

/-- Actual IV pulses are serial, including their half-open endpoints.
The positive native pause and event separation exclude overlapping labels. -/
theorem focus_serial {N : ℕ} {g v : ℝ → Fin N → ℝ} {H ρ : ℝ}
    (S : NativeSchedule g v H ρ) (t : ℝ) (i j : Fin N)
    (hi : nativeFocusPulse S t i = 1) (hj : nativeFocusPulse S t j = 1) : i = j := by
  classical
  have active (k : Fin N) (hk : nativeFocusPulse S t k = 1) :
      ∃ n s, (S.search n).event = some (s, k) ∧ s ≤ t ∧ t < s + ρ := by
    by_contra hn
    simp only [nativeFocusPulse, ite_eq_right hn] at hk
    exact zero_ne_one hk
  obtain ⟨n, s, hs, hst, hts⟩ := active i hi
  obtain ⟨m, u, hu, hut, htu⟩ := active j hj
  rcases lt_trichotomy n m with h | h | h
  · have hh := native_event_separated S h hs hu
    linarith
  · subst m
    exact congrArg Prod.snd (Option.some.inj (hs.symm.trans hu))
  · have hh := native_event_separated S h hu hs
    linarith

end
end MindFormal.CompanionTransactions
