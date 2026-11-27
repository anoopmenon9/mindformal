import MindFormal.Equations.NativeCore
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set
variable {N : ℕ} {guard score : ℝ → Fin N → ℝ} {release H : ℝ}

/-- A complete score certificate brackets the actual first native event.
The certificate covers every output and the actual eligibility interval;
qualification and dominance are separate conditions. -/
theorem native_first_certificate (S : NativeSearch guard score release H)
    (w : Fin N) {L U : ℝ} (hr : release ≤ U) (hU : U ≤ H)
    (hbefore : ∀ t, release ≤ t → t < L → ∀ j, guard t j < 0)
    (hqual : 0 ≤ guard U w)
    (hdominance : ∀ t ∈ Icc L U, ∀ j, j ≠ w → 0 ≤ guard t j →
      0 ≤ guard t w ∧ score t j < score t w) :
    ∃ t, t ∈ Icc L U ∧ S.event = some (t,w) := by
  cases he : S.event with
  | none => exact False.elim ((not_lt_of_ge hqual) (S.deferred he U ⟨hr,hU⟩ w))
  | some e =>
    rcases e with ⟨t,j⟩
    obtain ⟨hrt, htH, htq⟩ := S.attained t j he
    have htU : t ≤ U := by
      by_contra hn
      exact (not_lt_of_ge hqual) (S.earliest t j he U hr (lt_of_not_ge hn) w)
    have hLt : L ≤ t := by
      by_contra hn
      exact (not_lt_of_ge htq) (hbefore t hrt (lt_of_not_ge hn) j)
    have hj : j = w := by
      by_contra hj
      have hd := hdominance t ⟨hLt,htU⟩ j hj htq
      exact (not_lt_of_ge (S.maximal t j he w hd.1)) hd.2
    subst j
    exact ⟨t,⟨hLt,htU⟩,rfl⟩

/-- All output guards strictly below qualification on the eligible window
give genuine deferral, including an empty window. -/
theorem native_deferral_certificate (S : NativeSearch guard score release H)
    (hquiet : ∀ t ∈ Icc release H, ∀ j, guard t j < 0) : S.event = none := by
  cases he : S.event with
  | none => rfl
  | some e =>
    obtain ⟨hr,hh,hq⟩ := S.attained e.1 e.2 he
    exact False.elim ((not_lt_of_ge hq) (hquiet e.1 ⟨hr,hh⟩ e.2))

end
end MindFormal
