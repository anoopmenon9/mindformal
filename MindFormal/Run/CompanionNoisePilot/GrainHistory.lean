import MindFormal.Equations.CompanionNoisePilot.NativeProjection
import MindFormal.Run.HistoryPulse
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

def grainHistory (h : FiniteActionHistory (Fin 2)) : FiniteActionHistory (Fin 1) :=
  ⟨fun k ↦ ((h.val k).1, Sum.map (fun _ ↦ (0 : Fin 1)) id (h.val k).2), by
    obtain ⟨n,hn⟩ := h.property
    refine ⟨n,fun k hk ↦ ?_⟩
    simp [hn k hk, emptyActionSlot]⟩

theorem grainHistory_past (h : FiniteActionHistory (Fin 2)) (t : ℝ) :
    grainHistory (actionPast t h) = actionPast t (grainHistory h) := by
  apply Subtype.ext
  funext k
  by_cases hk : (h.val k).1 < t <;> simp [grainHistory,actionPast,hk,emptyActionSlot]

theorem grainHistory_native {g v : ℝ → Fin 2 → ℝ}
    {f w : ℝ → Fin 1 → ℝ} {H p p' : ℝ}
    (S : NativeSchedule g v H p) (T : NativeSchedule f w H p')
    (he : ∀ k, (T.search k).event =
      (S.search k).event.map (fun e ↦ (e.1, (0 : Fin 1)))) :
    grainHistory (nativeActionHistory S) = nativeActionHistory T := by
  apply Subtype.ext
  funext k
  cases hs : (S.search k).event with
  | none => simp [grainHistory, nativeActionHistory, he k, hs, emptyActionSlot]
  | some e => simp [grainHistory, nativeActionHistory, he k, hs]

theorem grainHistory_pulse (h : FiniteActionHistory (Fin 2)) (p t : ℝ) :
    historyPulse p (grainHistory h) t 0 =
      max (historyPulse p h t 0) (historyPulse p h t 1) := by
  let A (i : Fin 2) := ∃ k, (h.val k).2 = Sum.inl i ∧
    (h.val k).1 ≤ t ∧ t < (h.val k).1 + p
  have he : (∃ k, ((grainHistory h).val k).2 = Sum.inl 0 ∧
      ((grainHistory h).val k).1 ≤ t ∧ t < ((grainHistory h).val k).1 + p) ↔
      A 0 ∨ A 1 := by
    constructor
    · rintro ⟨k,hk,ht,hu⟩
      cases hs : (h.val k).2 with
      | inr u => simp [grainHistory,hs] at hk
      | inl i =>
        fin_cases i
        · exact Or.inl ⟨k,hs,ht,hu⟩
        · exact Or.inr ⟨k,hs,ht,hu⟩
    · rintro (⟨k,hk,ht,hu⟩ | ⟨k,hk,ht,hu⟩)
      all_goals exact ⟨k,by simp [grainHistory,hk],ht,hu⟩
  change (if _ then (1 : ℝ) else 0) = max (if A 0 then 1 else 0) (if A 1 then 1 else 0)
  rw [he]
  by_cases h0 : A 0 <;> by_cases h1 : A 1 <;> simp [h0,h1]

/-- Strict-past action windows and the full half-open windows differ only
at the countably many event times; cancellation is derived in time measure. -/
theorem strict_history_pulse_ae (h : FiniteActionHistory (Fin 2)) (p : ℝ) :
    ∀ᵐ t ∂volume, historyPulse p (actionPast t h) t = historyPulse p h t := by
  have hn : ∀ᵐ t ∂volume, ∀ k, t ≠ (h.val k).1 :=
    ae_all_iff.mpr fun k ↦ by
      apply ae_iff.mpr
      simpa only [not_not, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := (volume : Measure ℝ)) (h.val k).1)
  filter_upwards [hn] with t ht
  funext i
  have he : (∃ k, ((actionPast t h).val k).2 = Sum.inl i ∧
      ((actionPast t h).val k).1 ≤ t ∧ t < ((actionPast t h).val k).1 + p) ↔
      ∃ k, (h.val k).2 = Sum.inl i ∧ (h.val k).1 ≤ t ∧ t < (h.val k).1 + p := by
    constructor
    · rintro ⟨k,hk,hl,hu⟩
      by_cases hk' : (h.val k).1 < t
      · exact ⟨k,by simpa [actionPast,hk'] using hk,
          by simpa [actionPast,hk'] using hl,by simpa [actionPast,hk'] using hu⟩
      · simp [actionPast,hk',emptyActionSlot] at hk
    · rintro ⟨k,hk,hl,hu⟩
      have hk' : (h.val k).1 < t := lt_of_le_of_ne hl (ht k).symm
      exact ⟨k,by simpa [actionPast,hk'] using hk,
        by simpa [actionPast,hk'] using hl,by simpa [actionPast,hk'] using hu⟩
  simp only [historyPulse,he]

end
end MindFormal.CompanionNoisePilot
