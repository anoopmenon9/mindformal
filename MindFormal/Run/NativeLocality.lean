import MindFormal.Run.NativeHistory
import MindFormal.Equations.NativePriority
import MindFormal.Equations.NativeComparison
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set

/-- A native event survives a change of guard values that preserves their
threshold tests through the hit, and a change of score units preserving their
order at the hit. Releases agree and the new horizon contains the hit. -/
theorem native_event_local_order_transfer {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {r r' H K t : ℝ} (s : NativeSearch g v r H) (s' : NativeSearch f w r' K)
    (hr : r' = r) (i : Fin N) (he : s.event = some (t, i)) (htK : t ≤ K)
    (hg : ∀ u ∈ Icc r t, ∀ j, 0 ≤ g u j ↔ 0 ≤ f u j)
    (hv : ∀ j k, v t j ≤ v t k ↔ w t j ≤ w t k) :
    s'.event = some (t, i) := by
  subst r'
  obtain ⟨hrt, _, hq, hb, hm, hp⟩ := (native_event_iff s i).mp he
  refine (native_event_iff s' i).mpr ⟨hrt, htK, (hg t ⟨hrt, le_rfl⟩ i).mp hq,
    fun u hru hut j ↦ ?_, fun j hj ↦ ?_, fun j hj heq ↦ ?_⟩
  · exact lt_of_not_ge fun h ↦ (not_le_of_gt (hb u hru hut j))
      ((hg u ⟨hru, hut.le⟩ j).mpr h)
  · exact (hv j i).mp (hm j ((hg t ⟨hrt, le_rfl⟩ j).mpr hj))
  · exact hp j ((hg t ⟨hrt, le_rfl⟩ j).mpr hj)
      (le_antisymm ((hv j i).mpr heq.le) ((hv i j).mpr heq.symm.le))

/-- 02.12: a recorded native event survives any change of future guards or
scores. For finite labels and searches with the same release, guards agree
through the old hit and scores agree at that hit; horizons may differ provided
the old hit is in the new horizon. This deterministic lemma has no stochastic
loading premise; its coupled application uses constant additive amplitudes. -/
theorem native_event_local_transfer {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {r r' H K t : ℝ} (s : NativeSearch g v r H) (s' : NativeSearch f w r' K)
    (hr : r' = r) (i : Fin N) (he : s.event = some (t, i)) (htK : t ≤ K)
    (hg : ∀ u ∈ Icc r t, g u = f u) (hv : v t = w t) :
    s'.event = some (t, i) := by
  exact native_event_local_order_transfer s s' hr i he htK
    (fun u hu j ↦ by rw [hg u hu]) (fun j k ↦ by rw [hv])

/-- Preserving threshold tests and score order through a time preserves every
native slot through that time, with the same positive pause and priority. -/
theorem native_schedule_local_order_transfer {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H K pause a : ℝ} (s : NativeSchedule g v H pause)
    (s' : NativeSchedule f w K pause) (haK : a ≤ K)
    (hg : ∀ u ∈ Icc 0 a, ∀ j, 0 ≤ g u j ↔ 0 ≤ f u j)
    (hv : ∀ u ∈ Icc 0 a, ∀ j k, v u j ≤ v u k ↔ w u j ≤ w u k) :
    ∀ n t i, (s.search n).event = some (t, i) → t ≤ a →
      (s'.search n).event = some (t, i) := by
  intro n
  induction n with
  | zero =>
    intro t i he ht
    have hn : 0 ≤ t := by
      simpa [s.initial_release] using (s.search 0).attained t i he |>.1
    have hrel : s'.release 0 = s.release 0 :=
      s'.initial_release.trans s.initial_release.symm
    exact native_event_local_order_transfer (s.search 0) (s'.search 0) hrel i he (ht.trans haK)
      (fun u hu ↦ hg u ⟨by simpa [s.initial_release] using hu.1, hu.2.trans ht⟩)
      (hv t ⟨hn, ht⟩)
  | succ n ih =>
    intro t i he ht
    cases hp : (s.search n).event with
    | none => simp [s.terminal n hp] at he
    | some p =>
      have hnext := (s.search (n+1)).attained t i he
      rw [s.next_release n p.1 p.2 hp] at hnext
      have hpa : p.1 ≤ a := by linarith [s.positive_pause]
      have hp' := ih p.1 p.2 hp hpa
      have hrel : s'.release (n+1) = s.release (n+1) :=
        (s'.next_release n p.1 p.2 hp').trans (s.next_release n p.1 p.2 hp).symm
      have hn0 : 0 ≤ p.1 := (mul_nonneg (Nat.cast_nonneg n) s.positive_pause.le).trans
        (native_event_time_lower s n p.1 p.2 hp)
      have hrel0 : 0 ≤ s.release (n+1) := by
        rw [s.next_release n p.1 p.2 hp]
        exact add_nonneg hn0 s.positive_pause.le
      exact native_event_local_order_transfer (s.search (n+1)) (s'.search (n+1)) hrel i he
        (ht.trans haK) (fun u hu ↦ hg u ⟨hrel0.trans hu.1, hu.2.trans ht⟩)
        (hv t ⟨by linarith [s.positive_pause], ht⟩)

/-- 02.12: equal continuous-state observations through a time preserve
every native event at or before that time. Two schedules have finite labels,
the same positive pause, possibly different horizons H,K, and agreeing guards
and scores on [0,a], with a<=K. Future observations are unrestricted. This is
pathwise; constant amplitudes enter only the later physical application. -/
theorem native_schedule_local_transfer {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H K pause a : ℝ} (s : NativeSchedule g v H pause)
    (s' : NativeSchedule f w K pause) (haK : a ≤ K)
    (hg : ∀ u ∈ Icc 0 a, g u = f u) (hv : ∀ u ∈ Icc 0 a, v u = w u) :
    ∀ n t i, (s.search n).event = some (t, i) → t ≤ a →
      (s'.search n).event = some (t, i) := by
  exact native_schedule_local_order_transfer s s' haK
    (fun u hu j ↦ by rw [hg u hu]) (fun u hu j k ↦ by rw [hv u hu])

/-- Equal threshold tests and score orders on the whole horizon give equal
complete timed native histories, including all empty slots after deferral. -/
theorem native_history_order_eq {N : ℕ} {g f v w : ℝ → Fin N → ℝ}
    {H pause pause' : ℝ} (s : NativeSchedule g v H pause) (s' : NativeSchedule f w H pause')
    (hg : ∀ u ∈ Icc 0 H, ∀ j, 0 ≤ g u j ↔ 0 ≤ f u j)
    (hv : ∀ u ∈ Icc 0 H, ∀ j k, v u j ≤ v u k ↔ w u j ≤ w u k)
    (hpause : pause' = pause := by rfl) :
    nativeActionHistory s' = nativeActionHistory s := by
  subst pause'
  have hforward := native_schedule_local_order_transfer s s' le_rfl hg hv
  have hback := native_schedule_local_order_transfer s' s le_rfl
    (fun u hu j ↦ (hg u hu j).symm) (fun u hu j k ↦ (hv u hu j k).symm)
  have he (j : ℕ) : (s'.search j).event = (s.search j).event := by
    cases h : (s.search j).event with
    | none =>
      cases h' : (s'.search j).event with
      | none => rfl
      | some p =>
        have hb := hback j p.1 p.2 h' ((s'.search j).attained p.1 p.2 h').2.1
        rw [h] at hb
        contradiction
    | some p => exact hforward j p.1 p.2 h ((s.search j).attained p.1 p.2 h).2.1
  apply Subtype.ext
  funext j
  simp only [nativeActionHistory, he j]

/-- 02.12: retain the first n slots of a finite typed history. -/
def historyTake {C : Type*} (n : ℕ) (h : FiniteActionHistory C) : FiniteActionHistory C :=
  ⟨fun k ↦ if k < n then h.val k else emptyActionSlot C,
    n, fun k hk ↦ by simp [not_lt.mpr hk]⟩

/-- 02.12: an initial segment of a valid chronological finite history is
again valid, including canonical empty slots. The contents and cutoff index
are arbitrary; this algebraic result imposes no stochastic loading restriction. -/
theorem historyTake_chronological {C : Type*} (n : ℕ) (h : FiniteActionHistory C)
    (hh : ChronologicalHistory h) : ChronologicalHistory (historyTake n h) := by
  have hm (k : ℕ) (c : C) : ((historyTake n h).val k).2 = Sum.inl c ↔
      k < n ∧ (h.val k).2 = Sum.inl c := by
    by_cases hk : k < n <;> simp [historyTake, hk, emptyActionSlot]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k c hk
    obtain ⟨hkn, hk⟩ := (hm k c).mp hk
    simpa [historyTake, hkn] using hh.1 k c hk
  · intro k m c d hkm hk hmk
    obtain ⟨hkn, hk⟩ := (hm k c).mp hk
    obtain ⟨hmn, hmk⟩ := (hm m d).mp hmk
    simpa [historyTake, hkn, hmn] using hh.2.1 k m c d hkm hk hmk
  · intro k m d hkm hmk
    obtain ⟨hmn, hmk⟩ := (hm m d).mp hmk
    obtain ⟨c, hc⟩ := hh.2.2.1 k m d hkm hmk
    exact ⟨c, (hm k c).mpr ⟨hkm.trans hmn, hc⟩⟩
  · intro k hk
    by_cases hkn : k < n
    · have he : (h.val k).2 = Sum.inr () := by simpa [historyTake, hkn] using hk
      simpa [historyTake, hkn] using hh.2.2.2 k he
    · simp [historyTake, hkn]

/-- 02.12: the finite history of the first n native record slots. -/
def nativePrefixHistory {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (n : ℕ) : FiniteActionHistory (Fin N) :=
  historyTake n (nativeActionHistory s)

/-- 02.12: every native initial segment is a valid finite chronological
history. A supplied native schedule and a natural cutoff suffice, even if the
cutoff extends past deferral; no separate validity or stochastic premise is used. -/
theorem nativePrefixHistory_valid {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (n : ℕ) :
    ChronologicalHistory (nativePrefixHistory s n) := by
  exact historyTake_chronological n _ (nativeActionHistory_chronological s)

/-- 02.12: extending a native prefix by an actual next hit inserts exactly
that time and label into the previously empty slot. All earlier slots are
preserved. This deterministic identity is used by constant-amplitude coupling. -/
theorem nativePrefixHistory_succ {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause t : ℝ}
    (s : NativeSchedule g v H pause) (n : ℕ) (i : Fin N)
    (he : (s.search n).event = some (t, i)) :
    nativePrefixHistory s (n+1) = recordAction (nativePrefixHistory s n) n t i := by
  apply Subtype.ext
  funext k
  by_cases hk : k = n
  · subst k
    simp [nativePrefixHistory, historyTake, recordAction, nativeActionHistory, he]
  · by_cases hkn : k < n
    · simp only [nativePrefixHistory, historyTake, recordAction, Function.update_of_ne hk,
        ite_eq_left hkn, ite_eq_left (show k < n+1 by omega)]
    · simp only [nativePrefixHistory, historyTake, recordAction, Function.update_of_ne hk,
        ite_eq_right hkn, ite_eq_right (show ¬k < n+1 by omega)]

/-- 02.12: a prefix containing n actual native events has n<=1+floor(H/pause).
The positive pause is supplied by the schedule; the event witnesses, rather
than an assumed bound, establish the finite fuel for the coupled induction. -/
theorem native_prefix_count_bound {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (n : ℕ)
    (hn : ∀ k < n, ∃ p, (s.search k).event = some p) : n ≤ ⌊H / pause⌋₊ + 1 := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨p, hp⟩ := hn n (by omega)
    have hc := native_event_index_cap s hp
    omega

end
end MindFormal
