import MindFormal.Run.ResidualSearchShift
import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Tools.A617Choice.Held

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set RetainedClock
variable {N : ℕ} {g f : ℝ → Fin N → ℝ} {H ρ : ℝ}

/-- A quiet final refractory interval proves eligibility at the query cut
from the actual preceding events, including an empty closed prefix. -/
theorem quiet_cut_release (S : NativeSchedule g f H ρ) {a : ℝ}
    (ha : 0 ≤ a) (haH : a ≤ H)
    (hq : ∀ t ∈ Icc (a - ρ) a, ∀ i, g t i < 0) :
    max (S.release (nextIndex (nativeActionHistory (S.closedPrefix a haH)))) a - a = 0 := by
  let P := S.closedPrefix a haH
  have hr : S.release (nextIndex (nativeActionHistory P)) ≤ a := by
    by_cases hn : nextIndex (nativeActionHistory P) = 0
    · rw [hn, S.initial_release]
      exact ha
    · obtain ⟨t, i, he⟩ := native_last_exists P hn
      have heS := ((closed_event S a haH _ t i).mp he).1
      have ht := ((closed_event S a haH _ t i).mp he).2
      have hlt : t < a - ρ := by
        by_contra h
        exact (not_lt_of_ge ((S.search _).attained t i heS).2.2)
          (hq t ⟨le_of_not_gt h, ht⟩ i)
      have hnext := S.next_release _ t i heS
      have hi : nextIndex (nativeActionHistory P) - 1 + 1 =
          nextIndex (nativeActionHistory P) := by omega
      rw [hi] at hnext
      rw [hnext]
      linarith
  rw [max_eq_right hr, sub_self]

/-- The strict held inner test gives the actual native first mark after
an eligible cut. All offered rivals and all unoffered outputs are checked. -/
theorem native_held_inner {H ν E : ℝ} {g f : ℝ → Fin N → ℝ}
    (S : NativeSearch g f 0 H) (offered : Fin N → Prop)
    (target need : Fin N → ℝ) (hν : 0 < ν) (hE : 0 ≤ E)
    (hT : ∀ i, 0 ≤ target i) (hneed : ∀ i, offered i → E < need i)
    (herr : ∀ t ∈ Icc 0 H, ∀ i, offered i →
      |g t i - (held ν (target i) t - need i)| ≤ E)
    (hquiet : ∀ t ∈ Icc 0 H, ∀ i, ¬offered i → g t i < 0)
    (w : Fin N) (hw : offered w)
    (hdeadline : need w + E < held ν (target w) H)
    (hpair : ∀ j, j ≠ w → offered j → 0 < target j →
      (need w + E) * target j < (need j - E) * target w) :
    ∃ t ∈ Ioc 0 H, S.event = some (t, w) := by
  have hb : 0 < need w + E := by linarith [hneed w hw]
  have hH : 0 ≤ H := by
    by_contra hn
    have hm := held_monotone hν.le (hT w) (le_of_not_ge hn)
    rw [held_zero] at hm
    linarith
  have hi : 0 < target w := by
    by_contra hn
    have hz : target w = 0 := le_antisymm (le_of_not_gt hn) (hT w)
    simp only [hz, held, zero_mul] at hdeadline
    linarith
  obtain ⟨u, hu, hit⟩ := held_crossing hH hb hdeadline
  have rival (t : ℝ) (ht : t ∈ Icc 0 u) (j : Fin N) (hj : j ≠ w) : g t j < 0 := by
    have htH : t ∈ Icc 0 H := ⟨ht.1, ht.2.trans hu.2.le⟩
    by_cases ho : offered j
    · have hju : held ν (target j) u < need j - E := by
        by_cases hp : 0 < target j
        · exact held_pair hi hit (hpair j hj ho hp)
        · have hz : target j = 0 := le_antisymm (le_of_not_gt hp) (hT j)
          simpa only [hz, held, zero_mul] using sub_pos.mpr (hneed j ho)
      have hm := held_monotone hν.le (hT j) ht.2
      linarith [(abs_le.mp (herr t htH j ho)).2]
    · exact hquiet t htH j ho
  obtain ⟨t, ht, he⟩ := native_first_certificate S w (L := 0) (U := u) hu.1.le hu.2.le
    (by intro t ht hneg; linarith)
    (by have hh := (abs_le.mp (herr u ⟨hu.1.le, hu.2.le⟩ w hw)).1; rw [hit] at hh
        linarith)
    (by intro t ht j hj hq; exact False.elim (not_lt_of_ge hq (rival t ht j hj)))
  have htp : 0 < t := by
    by_contra hn
    have ht0 : t = 0 := le_antisymm (le_of_not_gt hn) ht.1
    have hq := (S.attained t w he).2.2
    rw [ht0] at hq
    have hh := (abs_le.mp (herr t ⟨ht.1, ht.2.trans hu.2.le⟩ w hw)).2
    rw [ht0, held_zero] at hh
    linarith [hneed w hw]
  exact ⟨t, ⟨htp, ht.2.trans hu.2.le⟩, he⟩

end
end MindFormal.A617Choice
