import MindFormal.Run.A699Shared.OnsetPulse
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {N : ℕ} {h : FiniteActionHistory (Fin N)} {ρ H : ℝ}

theorem last_slot_occupied (hn : nextIndex h ≠ 0) :
    ∃ i, (h.val (nextIndex h - 1)).2 = .inl i := by
  have hm := nextIndex_minimal h (show nextIndex h - 1 < nextIndex h by omega)
  cases he : (h.val (nextIndex h - 1)).2 with
  | inl i => exact ⟨i, rfl⟩
  | inr u => cases u; exact False.elim (hm he)

/-- Only the last selection can remain live after a separated history.
The prefix may be strict at its endpoint; no artificial closed-endpoint
search or qualifying mark is inserted. -/
theorem historyPulse_last (hh : ChronologicalHistory h)
    (hbefore : ∀ k i, (h.val k).2 = .inl i → (h.val k).1 ≤ H)
    (hsep : ∀ k l i j, k < l → (h.val k).2 = .inl i → (h.val l).2 = .inl j →
      (h.val k).1 + ρ ≤ (h.val l).1)
    (t : ℝ) (ht : H ≤ t) (i : Fin N) :
    historyPulse ρ h t i =
      if nextIndex h ≠ 0 ∧ (h.val (nextIndex h - 1)).2 = .inl i ∧
        t < (h.val (nextIndex h - 1)).1 + ρ then 1 else 0 := by
  unfold historyPulse
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hk, _, htk⟩
    have hklt : k < nextIndex h := by
      by_contra hn
      rw [chronological_after_next hh (le_of_not_gt hn)] at hk
      contradiction
    have hn : nextIndex h ≠ 0 := by omega
    obtain ⟨j, hj⟩ := last_slot_occupied hn
    have he : k = nextIndex h - 1 := by
      by_contra hne
      have hs := hsep k (nextIndex h - 1) i j (by omega) hk hj
      have hb := hbefore _ _ hj
      linarith
    subst k
    exact ⟨hn, hk, htk⟩
  · rintro ⟨hn, hi, hti⟩
    exact ⟨_, hi, (hbefore _ _ hi).trans ht, hti⟩

theorem remainingPulse_of_separated (hh : ChronologicalHistory h)
    (hbefore : ∀ k i, (h.val k).2 = .inl i → (h.val k).1 ≤ H)
    (hsep : ∀ k l i j, k < l → (h.val k).2 = .inl i → (h.val l).2 = .inl j →
      (h.val k).1 + ρ ≤ (h.val l).1)
    (enter : Fin N → ℝ≥0) (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    residualPulse enter ρ h (H + t) i =
      if t < remainingPulse H ρ enter h i then 1 else 0 := by
  rw [residualPulse, historyPulse_last hh hbefore hsep (H + t) (by linarith) i]
  unfold remainingPulse
  by_cases hlast : nextIndex h ≠ 0 ∧ (h.val (nextIndex h - 1)).2 = .inl i
  · have hn0 := hlast.1
    have hi := hlast.2
    simp only [ne_eq, hn0, hi, not_false_eq_true, true_and, and_true, ite_true,
      NNReal.coe_max, Real.coe_toNNReal']
    have he : t < max (max ((enter i : ℝ) - H) 0)
        (max ((h.val (nextIndex h - 1)).1 + ρ - H) 0) ↔
        H + t < enter i ∨ H + t < (h.val (nextIndex h - 1)).1 + ρ := by
      simp only [lt_max_iff]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inl (by linarith)
        · linarith
        · exact Or.inr (by linarith)
        · linarith
      · rintro (h | h)
        · exact Or.inl (Or.inl (by linarith))
        · exact Or.inr (Or.inl (by linarith))
    simp only [he]
    split_ifs <;> norm_num <;> tauto
  · have hn : ¬ (nextIndex h ≠ 0 ∧ (h.val (nextIndex h - 1)).2 = .inl i ∧
        H + t < (h.val (nextIndex h - 1)).1 + ρ) := fun h ↦ hlast ⟨h.1, h.2.1⟩
    simp only [hlast, hn, ite_false, max_zero, Real.coe_toNNReal']
    have he : t < max ((enter i : ℝ) - H) 0 ↔ H + t < enter i := by
      simp only [lt_max_iff]
      constructor
      · rintro (h | h) <;> linarith
      · intro h
        exact Or.inl (by linarith)
    simp only [he]
    split_ifs <;> norm_num

variable {g f : ℝ → Fin N → ℝ}

theorem native_slot_event (S : NativeSchedule g f H ρ) {k : ℕ} {i : Fin N}
    (hi : ((nativeActionHistory S).val k).2 = .inl i) :
    (S.search k).event = some (((nativeActionHistory S).val k).1, i) := by
  cases he : (S.search k).event with
  | none => simp [nativeActionHistory, he, emptyActionSlot] at hi
  | some p =>
    have hp : p.2 = i := by simpa only [nativeActionHistory, he, Sum.inl.injEq] using hi
    have hp' : p = (p.1, i) := Prod.ext rfl hp
    simpa only [nativeActionHistory, he] using congrArg some hp'

/-- The strict preparatory record decodes the exact future duration of
every inherited pulse, including a pulse expiring at onset. -/
theorem strict_remainingPulse (S : NativeSchedule g f H ρ)
    (c : ℝ) (enter : Fin N → ℝ≥0) (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    residualPulse enter ρ (actionPast c (nativeActionHistory S)) (c + t) i =
      if t < remainingPulse c ρ enter (actionPast c (nativeActionHistory S)) i then 1 else 0 := by
  apply remainingPulse_of_separated
    (actionPast_chronological (nativeActionHistory_chronological S) c)
    (fun k j hj ↦ ?_) (fun k l j q hkl hj hq ↦ ?_) enter t ht i
  · rw [strictPast_occupied c _ hj]
    exact ((strictPast_slot c _ k j).mp hj).1.le
  · rw [strictPast_occupied c _ hj, strictPast_occupied c _ hq]
    exact native_event_separated S hkl
      (native_slot_event S ((strictPast_slot c _ k j).mp hj).2)
      (native_slot_event S ((strictPast_slot c _ l q).mp hq).2)

/-- The elapsed native mode consists of the computed remaining pulse
and the proved onset-inclusive future schedule. It is exactly the
original mode at every nonnegative elapsed time, including endpoints. -/
theorem native_onset_mode (S : NativeSchedule g f H ρ)
    (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ H) (enter : Fin N → ℝ≥0)
    (F : NativeSchedule
      (residualGuard (remainingRelease c ρ 0 (actionPast c (nativeActionHistory S)))
        (fun t ↦ g (c + t))) (fun t ↦ f (c + t)) (H - c) ρ)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    residualPulse enter ρ (nativeActionHistory S) (c + t) i =
      residualPulse (remainingPulse c ρ enter (actionPast c (nativeActionHistory S)))
        ρ (nativeActionHistory F) t i := by
  rw [native_onset_pulse S enter c hc0 hc F t i, strict_remainingPulse S c enter t ht i]
  rfl

end
end MindFormal.A699Shared
