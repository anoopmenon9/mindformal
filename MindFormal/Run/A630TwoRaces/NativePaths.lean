import MindFormal.Run.A630TwoRaces.Requirements
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : MeasureTheory.Measure Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ}
  (r : ObservedContinuation μ ℱ A N n V Λ J)

theorem initial_release_zero (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool)
    (hr : r.release a ω c = 0) : r.nativeRelease H ω a c 0 = 0 := by
  unfold ObservedContinuation.nativeRelease
  rw [(r.nativeSchedule H ω a c).initial_release, hr]
  simp

def firstSearch (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool)
    (hr : r.release a ω c = 0) :
    NativeSearch (r.nativeGuard H ω a c) (r.nativeScore H ω a c) 0 H :=
  (r.nativeSearch H ω a c 0).reindex rfl rfl (initial_release_zero r H ω a c hr)

theorem firstSearch_event (H : ℝ≥0) (ω : Ω) (a : A) (c : Bool)
    (hr : r.release a ω c = 0) :
    (firstSearch r H ω a c hr).event = (r.nativeSearch H ω a c 0).event :=
  NativeSearch.reindex_event _ _ _ _

theorem guard_qualification {k m : ℕ} {T L : Type*}
    (R : PhysicalNativeReads k m T) (s : PhysicalState k m T L) (i : Fin k) :
    (0 ≤ R.guards true s i ↔ mindActivity s.val i ≥ R.awarenessBar ∧
      R.attention (physicalReadState i s) ≥ R.attentionBar) ∧
    (0 ≤ R.guards false s i ↔ R.outputs i = true ∧
      R.output (physicalReadState i s) ≥ R.actionBar) := by
  constructor
  · simp [PhysicalNativeReads.guards, sub_nonneg]
  · cases he : R.outputs i <;> simp [PhysicalNativeReads.guards, he, sub_nonneg]

theorem firstTime_le_iff {k : ℕ} {g f : ℝ → Fin k → ℝ} {H t : ℝ}
    (S : NativeSearch g f 0 H) (ht : t ∈ Icc 0 H) :
    firstTime S ≤ (t : WithTop ℝ) ↔ ∃ s ∈ Icc 0 t, ∃ i, 0 ≤ g s i := by
  rw [← not_lt, firstTime_after_iff S ht]
  push Not
  rfl

theorem held_action_evaluation {k : ℕ} {ν H : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (T z : Fin k → ℝ) (hT : ∀ i, 0 ≤ T i) (hz : ∀ i, 0 ≤ z i)
    (read : Fin k → C(NNReal, ℝ)) (hm : ∀ i, Monotone (read i))
    (bar : ℝ) (mask : Fin k → Bool)
    (S : NativeSearch
      (fun t i ↦ if mask i then read i (referenceActivity ν (T i) (z i) t).toNNReal - bar else -1)
      (fun t i ↦ read i (referenceActivity ν (T i) (z i) t).toNNReal) 0 H) :
    (∀ t ∈ Icc 0 H, firstTime S ≤ (t : WithTop ℝ) ↔
      heldFirstTime ν T z (fun i ↦ readRequirement (read i) bar)
        (Finset.univ.filter fun i ↦ mask i = true) ≤ (t : WithTop ℝ)) ∧
    (S.event = none ↔ (H : WithTop ℝ) <
      heldFirstTime ν T z (fun i ↦ readRequirement (read i) bar)
        (Finset.univ.filter fun i ↦ mask i = true)) ∧
    (∀ t i, S.event = some (t, i) ↔ 0 ≤ t ∧ t ≤ H ∧
      mask i = true ∧ bar ≤ read i (referenceActivity ν (T i) (z i) t).toNNReal ∧
      (∀ s, 0 ≤ s → s < t → ∀ j, mask j = true →
        read j (referenceActivity ν (T j) (z j) s).toNNReal < bar) ∧
      (∀ j, mask j = true → bar ≤ read j (referenceActivity ν (T j) (z j) t).toNNReal →
        read j (referenceActivity ν (T j) (z j) t).toNNReal ≤
          read i (referenceActivity ν (T i) (z i) t).toNNReal) ∧
      (∀ j, mask j = true → bar ≤ read j (referenceActivity ν (T j) (z j) t).toNNReal →
        read j (referenceActivity ν (T j) (z j) t).toNNReal =
          read i (referenceActivity ν (T i) (z i) t).toNNReal → i ≤ j)) := by
  classical
  have he (t) (ht : t ∈ Icc 0 H) := held_read_time hν ht.1 T z hT hz read hm bar
    (Finset.univ.filter fun i ↦ mask i = true)
  have hc (t) (ht : t ∈ Icc 0 H) : firstTime S ≤ (t : WithTop ℝ) ↔
      heldFirstTime ν T z (fun i ↦ readRequirement (read i) bar)
        (Finset.univ.filter fun i ↦ mask i = true) ≤ (t : WithTop ℝ) := by
    rw [firstTime_le_iff S ht, he t ht]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, i, hi⟩
      by_cases hm : mask i = true
      · exact ⟨i, hm, s, hs, by simpa [hm] using hi⟩
      · norm_num [hm] at hi
    · rintro ⟨i, hi, s, hs, hh⟩
      exact ⟨s, hs, i, by simpa [hi] using hh⟩
  refine ⟨hc, ?_, ?_⟩
  · rw [← not_le, ← hc H ⟨hH, le_rfl⟩, firstTime_le_iff S ⟨hH, le_rfl⟩,
      native_none_iff S]
    push Not
    rfl
  · intro t i
    rw [native_event_iff S]
    have q (s) (j) : (0 ≤ (if mask j then
        read j (referenceActivity ν (T j) (z j) s).toNNReal - bar else -1)) ↔
        mask j = true ∧ bar ≤ read j (referenceActivity ν (T j) (z j) s).toNNReal := by
      cases mask j <;> simp [sub_nonneg]
    have nq (s) (j) : ((if mask j then
        read j (referenceActivity ν (T j) (z j) s).toNNReal - bar else -1) < 0) ↔
        (mask j = true → read j (referenceActivity ν (T j) (z j) s).toNNReal < bar) := by
      cases mask j <;> simp
    simp only [q, nq, and_imp, and_assoc]

theorem held_focus_evaluation {k : ℕ} {ν H : ℝ} (hν : 0 < ν)
    (T z : Fin k → ℝ) (hT : ∀ i, 0 ≤ T i) (hz : ∀ i, 0 ≤ z i)
    (read : Fin k → C(NNReal, ℝ)) (hm : ∀ i, Monotone (read i)) (α bar : ℝ)
    (S : NativeSearch
      (fun t i ↦ min (referenceActivity ν (T i) (z i) t - α)
        (read i (referenceActivity ν (T i) (z i) t).toNNReal - bar))
      (fun t i ↦ read i (referenceActivity ν (T i) (z i) t).toNNReal) 0 H) :
    (∀ t ∈ Icc 0 H, firstTime S ≤ (t : WithTop ℝ) ↔
      heldFirstTime ν T z (fun i ↦ focusRequirement α (readRequirement (read i) bar))
        Finset.univ ≤ (t : WithTop ℝ)) ∧
    (∀ t i, S.event = some (t, i) ↔ 0 ≤ t ∧ t ≤ H ∧
      (α ≤ referenceActivity ν (T i) (z i) t ∧
        bar ≤ read i (referenceActivity ν (T i) (z i) t).toNNReal) ∧
      (∀ s, 0 ≤ s → s < t → ∀ j, referenceActivity ν (T j) (z j) s < α ∨
        read j (referenceActivity ν (T j) (z j) s).toNNReal < bar) ∧
      (∀ j, α ≤ referenceActivity ν (T j) (z j) t →
        bar ≤ read j (referenceActivity ν (T j) (z j) t).toNNReal →
        read j (referenceActivity ν (T j) (z j) t).toNNReal ≤
          read i (referenceActivity ν (T i) (z i) t).toNNReal) ∧
      (∀ j, α ≤ referenceActivity ν (T j) (z j) t →
        bar ≤ read j (referenceActivity ν (T j) (z j) t).toNNReal →
        read j (referenceActivity ν (T j) (z j) t).toNNReal =
          read i (referenceActivity ν (T i) (z i) t).toNNReal → i ≤ j)) := by
  constructor
  · intro t ht
    rw [firstTime_le_iff S ht, held_focus_time hν ht.1 T z hT hz read hm α bar]
    simp only [le_min_iff, sub_nonneg]
    constructor
    · rintro ⟨s, hs, i, hi⟩; exact ⟨i, s, hs, hi⟩
    · rintro ⟨i, s, hs, hi⟩; exact ⟨s, hs, i, hi⟩
  · intro t i
    rw [native_event_iff S]
    simp only [le_min_iff, sub_nonneg, min_lt_iff, sub_lt_zero, and_imp]

end
end MindFormal.A630TwoRaces
