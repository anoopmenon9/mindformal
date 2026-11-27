import MindFormal.Run.NativeHistory

set_option linter.style.header false

namespace MindFormal.A695LearningValue
noncomputable section
attribute [local instance] Classical.propDecidable

variable {N : ℕ} {g q g' q' : ℝ → Fin N → ℝ} {H H' p : ℝ}

theorem native_pulse_of_records
    (S : NativeSchedule g q H p) (T : NativeSchedule g' q' H' p)
    (he : ∀ k, (S.search k).event = (T.search k).event) (t : ℝ) (i : Fin N) :
    nativeFocusPulse S t i = nativeFocusPulse T t i := by
  simp only [nativeFocusPulse]
  congr 1
  apply propext
  constructor
  · rintro ⟨k,u,hk,hu,hp⟩
    exact ⟨k,u,(he k).symm.trans hk,hu,hp⟩
  · rintro ⟨k,u,hk,hu,hp⟩
    exact ⟨k,u,(he k).trans hk,hu,hp⟩

/-- Earlier records determine the pulses strictly before the next possible
refractory release, without a hypothesis about that release's event. -/
theorem native_prefix_pulse_eq
    (S : NativeSchedule g q H p) (T : NativeSchedule g' q' H' p)
    (m : ℕ) (he : ∀ k < m, (S.search k).event = (T.search k).event)
    {t : ℝ} (ht : t < (m : ℝ) * p) (i : Fin N) :
    nativeFocusPulse S t i = nativeFocusPulse T t i := by
  have small {gg qq : ℝ → Fin N → ℝ} {HH : ℝ}
      (U : NativeSchedule gg qq HH p) {k : ℕ} {u : ℝ}
      (hk : (U.search k).event = some (u,i)) (hu : u ≤ t) : k < m := by
    by_contra hn
    have hm : m ≤ k := Nat.le_of_not_gt hn
    have hc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (m:ℝ)≤k)
      U.positive_pause.le
    have hl := native_event_time_lower U k u i hk
    linarith
  simp only [nativeFocusPulse]
  congr 1
  apply propext
  constructor
  · rintro ⟨k,u,hk,hu,hp⟩
    exact ⟨k,u,(he k (small S hk hu)).symm.trans hk,hu,hp⟩
  · rintro ⟨k,u,hk,hu,hp⟩
    exact ⟨k,u,(he k (small T hk hu)).trans hk,hu,hp⟩

/-- If one schedule has a first extra event while the other has stopped,
their already established records determine every pulse before that event.
This is the causal input needed to rule out an extra event by a corridor. -/
theorem native_pulse_eq_before_current
    (S : NativeSchedule g q H p) (T : NativeSchedule g' q' H' p)
    (m : ℕ) (he : ∀ k < m, (S.search k).event = (T.search k).event)
    {t₀ : ℝ} {j : Fin N} (hs : (S.search m).event = some (t₀, j))
    (hn : (T.search m).event = none) {t : ℝ} (ht : t < t₀) (i : Fin N) :
    nativeFocusPulse S t i = nativeFocusPulse T t i := by
  have smallS {k : ℕ} {u : ℝ} (hk : (S.search k).event = some (u,i))
      (hu : u ≤ t) : k < m := by
    by_contra hkm
    rcases eq_or_lt_of_le (Nat.le_of_not_gt hkm) with hmk|hmk
    · subst k
      have hpair := Option.some.inj (hs.symm.trans hk)
      have ht₀ : t₀ = u := congrArg Prod.fst hpair
      linarith
    · have hsep := native_event_separated S hmk hs hk
      linarith [S.positive_pause]
  have smallT {k : ℕ} {u : ℝ} (hk : (T.search k).event = some (u,i)) : k < m := by
    by_contra hkm
    have hz := native_terminal_after T m k (Nat.le_of_not_gt hkm) hn
    rw [hz] at hk
    contradiction
  simp only [nativeFocusPulse]
  congr 1
  apply propext
  constructor
  · rintro ⟨k,u,hk,hu,hp⟩
    exact ⟨k,u,(he k (smallS hk hu)).symm.trans hk,hu,hp⟩
  · rintro ⟨k,u,hk,hu,hp⟩
    exact ⟨k,u,(he k (smallT hk)).trans hk,hu,hp⟩

end
end MindFormal.A695LearningValue
