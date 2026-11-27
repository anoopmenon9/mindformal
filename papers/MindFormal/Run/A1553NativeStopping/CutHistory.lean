/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.ActualView

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
  A1067NativeFlowKernel RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {N : ℕ}

/-- A later closed record contains the same reads within the earlier deadline. -/
theorem firstSlot_limit {t d : ℝ≥0} (ht : d ≤ t) (h : FiniteActionHistory (Fin N)) :
    firstSlot d (censorHistory t h) = firstSlot d h := by
  rw [firstSlot, censorHistory_censorHistory, min_eq_left (WithTop.coe_le_coe.mpr ht)]
  rfl

/-- Strict V history is empty at a cut before the terminal event. -/
theorem strictV_empty {d t : ℝ≥0} {h : FiniteActionHistory (Fin N)}
    (hh : ChronologicalHistory h) (ht : t < phaseHit d (firstSlot d h)) :
    nextIndex (actionPast (t : ℝ) h) = 0 := by
  by_contra hn
  have he := nextIndex_minimal (actionPast (t : ℝ) h) (Nat.pos_of_ne_zero hn)
  rcases hs : ((actionPast (t : ℝ) h).val 0).2 with j | u
  · obtain ⟨hbefore, hj⟩ := (strictPast_slot (t : ℝ) h 0 j).mp hs
    have htd := ht.trans_le (phaseHit_le _)
    have h₀ : (h.val 0).1.toNNReal < t := by
      exact (Real.toNNReal_lt_iff_lt_coe (hh.1 0 j hj)).mpr hbefore
    have hslot : firstSlot d h = h.val 0 := by
      rw [firstSlot, censorHistory_val]
      exact ite_eq_left (show slotTime (h.val 0) ≤ (d : WithTop ℝ≥0) from
        WithTop.coe_le_coe.mpr (h₀.le.trans htd.le))
    rw [hslot, phaseHit, hj, min_eq_right (h₀.le.trans htd.le)] at ht
    exact (lt_asymm h₀ ht)
  · exact he (by cases u; exact hs)

/-- Translate the closed first slot and keep a deferred slot isolated. -/
theorem firstSlot_onset {d t : ℝ≥0} {h : FiniteActionHistory (Fin N)}
    (hh : ChronologicalHistory h) (ht : t < phaseHit d (firstSlot d h)) :
    firstSlot (d - t) (onsetHistory (t : ℝ) h) =
      shiftActionSlot (-(t : ℝ)) (firstSlot d h) := by
  have hz := strictV_empty hh ht
  have htd : t ≤ d := ht.le.trans (phaseHit_le _)
  have hhead : (onsetHistory (t : ℝ) h).val 0 = shiftActionSlot (-(t : ℝ)) (h.val 0) := by
    simp only [onsetHistory, hz, zero_add]
  have hdifference : (↑(d - t) : ℝ) = (d : ℝ) - (t : ℝ) := NNReal.coe_sub htd
  rcases hj : (h.val 0).2 with j | u
  · have hoff : ((shiftActionSlot (-(t : ℝ)) (h.val 0)).1 : ℝ) = (h.val 0).1 - (t : ℝ) := by
      simp [shiftActionSlot, hj, sub_eq_add_neg, add_comm]
    have hiff : slotTime (shiftActionSlot (-(t : ℝ)) (h.val 0)) ≤ (↑(d - t) : WithTop ℝ≥0) ↔
        slotTime (h.val 0) ≤ (d : WithTop ℝ≥0) := by
      simp only [slotTime, WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe, hoff, hdifference]
      exact sub_le_sub_iff_right _
    simp only [firstSlot, censorHistory_val, hhead, hiff]
    split_ifs
    · rfl
    · rfl
  · have he := hh.2.2.2 0 (by cases u; exact hj)
    simp only [firstSlot, censorHistory_val, hhead, he]
    rw [show shiftActionSlot (-(t : ℝ)) (emptyActionSlot (Fin N)) = emptyActionSlot _ by rfl]
    split_ifs <;> rfl

/-- The elapsed stop shifts by the cut time while living, including a stop
at the closed deadline with a nonempty mark. -/
theorem firstDuration_onset {d t : ℝ≥0} {h : FiniteActionHistory (Fin N)}
    (hh : ChronologicalHistory h) (ht : t < phaseHit d (firstSlot d h)) :
    phaseHit (d - t) (firstSlot (d - t) (onsetHistory (t : ℝ) h)) =
      phaseHit d (firstSlot d h) - t := by
  rw [firstSlot_onset hh ht]
  let sl := firstSlot d h
  change phaseHit (d - t) (shiftActionSlot (-(t : ℝ)) sl) = phaseHit d sl - t
  rcases he : sl.2 with i | u
  · have hd : sl.1.toNNReal ≤ d := (firstSlot_full_time he).2
    have ht' : t ≤ sl.1.toNNReal := ht.le.trans (by
      change phaseHit d sl ≤ sl.1.toNNReal
      rw [phaseHit, he, min_eq_right hd])
    have hs : 0 ≤ sl.1 := (censorHistory_chronological d hh).1 0 i he
    have hreal : (t : ℝ) ≤ sl.1 := by
      simpa only [Real.coe_toNNReal _ hs] using NNReal.coe_le_coe.mpr ht'
    have he' : (-(t : ℝ) + sl.1).toNNReal = sl.1.toNNReal - t := by
      apply NNReal.eq
      rw [NNReal.coe_sub ht', Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (by linarith)]
      ring
    simp only [phaseHit, shiftActionSlot, he, he', min_eq_right hd,
      min_eq_right (tsub_le_tsub_right hd t)]
  · simp only [phaseHit, shiftActionSlot, he, emptyActionSlot]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 inferInstance} {n p q m : ℕ}
  {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  (E : NExp hB N n p q) {H : ℝ≥0} (x : Ω → LiveStart H N n p q)
  {I : EquationInstance N n (Fin p) (Fin q) (Fin m)} (hmem : E.observed.member () = I)
  (hrel : ∀ ω c, E.observed.release () ω c =
    if c then focusDebt (I.pause true) (x ω).1.val.2.2 else 0)
  (hpulse : ∀ ω, E.observed.pulseRemaining () ω = focusPulse (I.pause true) (x ω).1.val.2.2)
  (inp : Fin N) {τ : Ω → ℝ≥0}

include hmem hrel hpulse inp in
theorem cutMemory_decode (ω : Ω) :
    let a := (advanceLive (x ω) (τ ω) (E.observed.path () (τ ω) ω)
      (E.observed.records (τ ω) ω () true).val).1.val.2.2
    cutRelease E.observed τ () ω true = focusDebt (I.pause true) a ∧
      cutPulse E.observed τ () ω = focusPulse (I.pause true) a := by
  let : NeZero N := ⟨by have := inp.isLt; omega⟩
  let hist := (E.observed.records (τ ω) ω () true).val
  have hy : (E.observed.release () ω true : ℝ) = focusDebt (I.pause true) (x ω).1.val.2.2 := by
    rw [hrel, ite_eq_left rfl]
  have hb : ∀ j i, ((actionPast (τ ω) hist).val j).2 = .inl i →
      ((actionPast (τ ω) hist).val j).1 ≤ (τ ω : ℝ) := by
    intro j i hi
    rw [strictPast_occupied _ _ hi]
    exact ((strictPast_slot _ _ _ _).mp hi).1.le
  have hre : ∀ j i, ((actionPast (τ ω) hist).val j).2 = .inl i →
      (focusDebt (I.pause true) (x ω).1.val.2.2 : ℝ) ≤
        ((actionPast (τ ω) hist).val j).1 := by
    intro j i hi
    have hj : (fslot E (τ ω) j ω).2 = .inl i := ((strictPast_slot _ _ _ _).mp hi).2
    have ht := release_enter_le_hit E (τ ω)
      (j := j) (ω := ω) (i := i) (by simp [nativeLabel, phaseLabel, hj])
    have hf : SlotFull (fslot E (τ ω) j ω) := by simp [SlotFull, hj]
    rw [nativeHit_slot E (τ ω) hf, hy] at ht
    rw [strictPast_occupied _ _ hi]
    exact ht
  obtain ⟨hr, hp⟩ := advanceMemory_decode (I.pause true)
    (hmem ▸ E.observed.pause_positive () true) (x ω).1.val.2.2 (τ ω)
    (actionPast (τ ω) hist) hb hre
  dsimp only [advanceLive]
  simp only [cutRelease, cutPulse, hmem, hrel, hpulse, ite_true]
  exact ⟨hr.symm, hp.symm⟩

end
end MindFormal.A1553NativeStopping
