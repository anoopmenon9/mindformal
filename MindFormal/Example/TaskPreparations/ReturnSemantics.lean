import MindFormal.Example.TaskPreparations.Returns
import MindFormal.Example.TaskPreparations.NativeActs
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! A returned pulse is identified with its own native act, using the original
refractory separation and strict-past history. No return or last-act premise is added. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem pulseMark_native {N : ℕ} {guard score : ℝ → Fin N → ℝ} {H pause : ℝ}
    (S : NativeSchedule guard score H pause) (n : ℕ) (t : ℝ) (i : Fin N)
    (he : (S.search n).event = some (t, i)) (duration u : ℝ)
    (hd : duration ≤ pause) (hu : u ∈ Ioo t (t + duration)) :
    pulseMark duration u (actionPast u (nativeActionHistory S)) = Sum.inl i := by
  let : DecidableEq (Fin N) := fun a b ↦ Classical.propDecidable (a = b)
  let h := nativeActionHistory S
  have hs : h.val n = (t, Sum.inl i) := by simp [h, nativeActionHistory, he]
  have hc := nativeActionHistory_chronological S
  have hp : (actionPast u h).val n = (t, Sum.inl i) := by
    simp [actionPast, hs, hu.1]
  have hn : nextIndex (actionPast u h) = n + 1 := by
    apply (Nat.find_eq_iff _).mpr
    constructor
    · cases hj : (S.search (n + 1)).event with
      | none => simp [actionPast, h, nativeActionHistory, hj, emptyActionSlot]
      | some p =>
          have hsep := native_event_separated S (Nat.lt_succ_self n) he hj
          have hnot : ¬ p.1 < u := by linarith [hu.2]
          simp [actionPast, h, nativeActionHistory, hj, hnot, emptyActionSlot]
    · intro k hk
      by_cases hkn : k = n
      · subst k
        simp [hp]
      have hlt : k < n := by omega
      obtain ⟨j, hj⟩ := hc.2.2.1 k n i hlt (by simpa [h] using congrArg Prod.snd hs)
      have ht := hc.2.1 k n j i hlt hj (by simpa [h] using congrArg Prod.snd hs)
      have hku : (h.val k).1 < u := by
        change (h.val k).1 < (h.val n).1 at ht
        rw [hs] at ht
        linarith [hu.1]
      simpa [actionPast, hku, h] using (show (h.val k).2 ≠ Sum.inr () by
        rw [show (h.val k).2 = Sum.inl j from hj]
        simp)
  have hl : lastSlot (actionPast u h) = (t, Sum.inl i) := by
    simp only [lastSlot, hn, Nat.add_sub_cancel]
    exact hp
  change pulseMark duration u (actionPast u h) = Sum.inl i
  unfold pulseMark
  rw [hn, hl]
  simp [hu.1, hu.2]

theorem native_event_at_later_horizon {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H u t : ℝ) (c : Bool) (k : ℕ) (i : Fin N)
    (he : ((G.native H c).search k).event = some (t, i)) (htu : t ≤ u) :
    ((G.native u c).search k).event = some (t, i) := by
  rcases le_total H u with hHu | huH
  · have hh := native_schedule_horizon_compatible hHu (G.native H c) (G.native u c) k
    exact ((censorNativeEvent_some H _ (t, i)).mp (hh.symm.trans he)).1
  · rw [native_schedule_horizon_compatible huH (G.native u c) (G.native H c) k, he]
    simp only [censorNativeEvent, htu, ite_true]

theorem physical_history_native {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (c : Bool) :
    ((G.toFinite H).coupledHistory c).val = nativeActionHistory (G.native H c) := by
  rw [(physical_coupled_solution (G.toFinite H)).2 c]
  apply Subtype.ext
  funext k
  change (match G.finiteEvent H c k with
    | none => emptyActionSlot (Fin N) | some p => (p.1, Sum.inl p.2)) = _
  rw [← physicalGlobal_native_event]
  rfl

theorem actual_return_mark {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : StateExperiment Ω N 2 Unit Unit (Coord N)) (ω : Ω) (H : ℝ≥0)
    (k : ℕ) (t : ℝ) (i : Fin N) (he : E.supportRecord H false k ω = (t, Sum.inl i))
    (duration u : ℝ) (hd : duration ≤ E.mind.pause false)
    (hu : u ∈ Ioo t (t + duration)) :
    pulseMark duration u (actionPast u
      (((E.supportHistory ω).toFinite u.toNNReal).coupledHistory false).val) = Sum.inl i := by
  let G := E.supportHistory ω
  have hev := (E.support_record_event_iff H false k ω t i).mp he
  have ht0 : 0 ≤ t := by
    have hh := native_event_time_lower (G.native H false) k t i hev
    exact (mul_nonneg (Nat.cast_nonneg k) (G.pause_pos false).le).trans hh
  have hu0 : 0 ≤ u := ht0.trans hu.1.le
  rw [physical_history_native]
  apply pulseMark_native _ k t i _ duration u hd hu
  rw [Real.coe_toNNReal u hu0]
  exact native_event_at_later_horizon G H u t false k i hev hu.1.le

end
end MindFormal.TaskPreparations
