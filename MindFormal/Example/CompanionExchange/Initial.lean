import MindFormal.Example.CompanionExchange.Sample
import MindFormal.Example.CompanionExchange.Reads

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ReceiptTiming RetainedClock
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {ε : ℝ} {K : Fin 2 → ℝ} {hε : 0 < ε} {hε1 : ε ≤ 1}
  {hK : ∀ j, K j ∈ Icc (0 : ℝ) 1}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB}
  {L : r.Regulator} {ω : Ω} {j : Fin 2}

theorem NativeSample.at_release (P : NativeSample L ω j)
    (c : Bool) (k : ℕ) {t : ℝ} (ht : t ∈ Icc 0 (11 : ℝ)) (w : Content)
    (hr : (completeExchange L).observed.nativeRelease 11 ω j c k = t)
    (hg : 0 ≤ (pairMind j ε).reads.guards c (physicalRetract (P.sharp.state t)) w)
    (hs : ∀ i, i ≠ w →
      0 ≤ (pairMind j ε).reads.guards c (physicalRetract (P.sharp.state t)) i →
      (pairMind j ε).reads.scores c (physicalRetract (P.sharp.state t)) i <
        (pairMind j ε).reads.scores c (physicalRetract (P.sharp.state t)) w) :
    ((completeExchange L).observed.records 11 ω j c).val.val k = (t, Sum.inl w) := by
  have hm : (completeExchange L).observed.RaceMargin 11 ω j c k w t t := by
    refine ⟨hr.le, ht.2, ?_, ?_, ?_⟩
    · intro s hs hst
      rw [hr] at hs
      exact (not_lt_of_ge hs hst).elim
    · rw [P.guard ht c]
      exact hg
    · intro s hst i hi hgi
      have he : s = t := le_antisymm hst.2 hst.1
      subst s
      rw [P.guard ht c] at hgi ⊢
      rw [P.score ht c]
      exact ⟨hg, hs i hi hgi⟩
  obtain ⟨s, hs, hm⟩ := hm.native_mark
  simpa only [le_antisymm hs.2 hs.1] using hm

/-- Both native clocks select the offered new good from the printed preparation. -/
theorem NativeSample.initial_act (P : NativeSample L ω j) (c : Bool) :
    ((completeExchange L).observed.records 11 ω j c).val.val 0 = (0, Sum.inl a) := by
  apply P.at_release c 0 (by norm_num) a
  · rw [A678NativeEncounter.release_zero]
    rfl
  · rw [P.initial]
    cases c
    · rw [pair_action_guard j ε entering.val entering.property, entering_output]
      norm_num [a]
    · rw [pair_focus_guard j ε entering.val entering.property, entering_activity]
      norm_num [a]
  · intro i hi _
    rw [P.initial]
    cases c
    · rw [pair_action_score j ε entering.val entering.property,
        pair_action_score j ε entering.val entering.property, entering_output,
        entering_output, ite_eq_right hi, ite_eq_left rfl]
      split_ifs <;> norm_num
    · rw [pair_focus_score j ε entering.val entering.property,
        pair_focus_score j ε entering.val entering.property, entering_activity,
        entering_activity, ite_eq_right hi, ite_eq_left rfl]
      norm_num

theorem NativeSample.test_release (P : NativeSample L ω j) :
    (completeExchange L).observed.nativeRelease 11 ω j false 1 = 10 := by
  have h := A678NativeEncounter.release_next (completeExchange L) 11 ω j false 0 0 a
    (P.initial_act false)
  change (completeExchange L).observed.nativeRelease 11 ω j false 1 =
    0 + ((10 : ℚ) : ℝ) at h
  norm_num at h
  exact h

/-- Lockout, rather than a selected act-history premise, fixes the held packet. -/
theorem trial_allocation (P : ∀ j, NativeSample L ω j) {t : ℝ}
    (ht : t ∈ Ioc 0 (10 : ℝ)) :
    allocation (fun j ↦ actionPast t (r.records 11 ω j false).val) = true := by
  let : DecidableEq Content := fun i k ↦ Classical.propDecidable (i = k)
  let E := completeExchange L
  let h : Requests := fun j ↦ actionPast t (E.observed.records 11 ω j false).val
  have h0 (j : Fin 2) : (h j).val 0 = (0, Sum.inl a) := by
    change (if ((E.observed.records 11 ω j false).val.val 0).1 < t then
      (E.observed.records 11 ω j false).val.val 0 else emptyActionSlot Content) = _
    rw [(P j).initial_act false]
    simp only [ht.1, ite_true]
  have h1 (j : Fin 2) : ((h j).val 1).2 = Sum.inr () := by
    change (if ((E.observed.records 11 ω j false).val.val 1).1 < t then
      (E.observed.records 11 ω j false).val.val 1 else emptyActionSlot Content).2 = _
    rw [E.observed.native_record_slot]
    cases he : (E.observed.nativeSearch 11 ω j false 1).event with
    | none => simp [emptyActionSlot]
    | some p =>
      have ha := (E.observed.nativeSearch 11 ω j false 1).attained p.1 p.2 he
      rw [(P j).test_release] at ha
      simp only [not_lt.mpr (ht.2.trans ha.1), ite_false, emptyActionSlot]
  have hn (j : Fin 2) : nextIndex (h j) = 1 := by
    have hle : nextIndex (h j) ≤ 1 := by
      unfold nextIndex
      exact Nat.find_min' _ (h1 j)
    have hne : nextIndex (h j) ≠ 0 := by
      intro he
      have ha : ((h j).val (nextIndex (h j))).2 = Sum.inr () := by
        unfold nextIndex
        exact Nat.find_spec (exists_empty (h j))
      rw [he, h0 j] at ha
      cases ha
    omega
  change allocation h = true
  simp only [allocation, hn, min_self, allocationAfter, h0, and_self, ite_true]

end
end MindFormal.CompanionExchange
