/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.ReplayPath
import MindFormal.Run.A699Shared.OnsetCarry

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ContinuousMap
  A699Shared A1067NativeFlowKernel
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {N n p q m : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ F B} [NeZero N] (E : NExp hB N n p q) (H : ℝ≥0)

def nativeHit (j : ℕ) (ω : Ω) : ℝ≥0 := phaseHit H (fslot E H j ω)
def nativeLabel (j : ℕ) (ω : Ω) : Option (Fin N) := phaseLabel (fslot E H j ω)

/-- The native release is capped at the deadline for the purposes of physical
replay. An absent focus has no hot interval. -/
def nativeRelease : ℕ → Ω → ℝ≥0
  | 0, ω => min H (E.observed.release () ω true)
  | j + 1, ω => min H (nativeHit E H j ω + ((E.observed.member ()).pause true).toNNReal)

omit [NeZero N] in
theorem nativeHit_le (j : ℕ) (ω : Ω) : nativeHit E H j ω ≤ H := phaseHit_le _

omit [NeZero N] in
theorem nativeRelease_le (j : ℕ) (ω : Ω) : nativeRelease E H j ω ≤ H := by
  cases j <;> exact min_le_left _ _

omit [NeZero N] in
theorem nativeRelease_after (j : ℕ) (ω : Ω) :
    nativeHit E H j ω ≤ nativeRelease E H (j + 1) ω :=
  le_min (nativeHit_le E H j ω) le_self_add

omit [NeZero N] in
private theorem nativeLabel_some {j : ℕ} {ω : Ω} {i : Fin N} :
    nativeLabel E H j ω = some i ↔ (fslot E H j ω).2 = Sum.inl i := by
  unfold nativeLabel phaseLabel
  cases (fslot E H j ω).2 <;> simp

omit [NeZero N] in
private theorem nativeHit_none {j : ℕ} {ω : Ω} (h : nativeLabel E H j ω = none) :
    nativeHit E H j ω = H := by
  unfold nativeLabel phaseLabel at h
  unfold nativeHit phaseHit
  cases he : (fslot E H j ω).2 <;> simp_all

omit [NeZero N] in
theorem nativeHit_slot {j : ℕ} {ω : Ω} (hf : SlotFull (fslot E H j ω)) :
    (nativeHit E H j ω : ℝ) = (fslot E H j ω).1 := by
  obtain ⟨i, hi, h₀, hH, _⟩ := fslot_full E H j ω hf
  have ht : (fslot E H j ω).1.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr hH
  simp only [nativeHit, phaseHit, show (fslot E H j ω).2 = Sum.inl i from congrArg Prod.snd hi,
    min_eq_right ht, Real.coe_toNNReal _ h₀]

omit [NeZero N] in
private theorem nativeFocus_event {j : ℕ} {ω : Ω} {i : Fin N}
    (hi : nativeLabel E H j ω = some i) :
    ((fSched (H := H) E ω).search j).event = some ((nativeHit E H j ω : ℝ), i) := by
  have h := (nativeLabel_some E H).mp hi
  have hf : SlotFull (fslot E H j ω) := by
    unfold SlotFull
    rw [h]
    exact Sum.inl_ne_inr
  rw [nativeHit_slot E H hf]
  exact native_slot_event _ h

omit [NeZero N] in
theorem nativeFocus_separated {j k : ℕ} {ω : Ω} {i l : Fin N} (hjk : j < k)
    (hi : nativeLabel E H j ω = some i) (hl : nativeLabel E H k ω = some l) :
    (nativeHit E H j ω : ℝ) + (E.observed.member ()).pause true ≤ nativeHit E H k ω :=
  native_event_separated _ hjk (nativeFocus_event E H hi) (nativeFocus_event E H hl)

omit [NeZero N] in
private theorem occupied_label {j : ℕ} {ω : Ω} (hf : SlotFull (fslot E H j ω)) :
    ∃ i, nativeLabel E H j ω = some i := by
  obtain ⟨i, hi, -⟩ := fslot_full E H j ω hf
  exact ⟨i, (nativeLabel_some E H).mpr (congrArg Prod.snd hi)⟩

omit [NeZero N] in
private theorem nativeLabel_full {j : ℕ} {ω : Ω} {i : Fin N}
    (hi : nativeLabel E H j ω = some i) : SlotFull (fslot E H j ω) := by
  unfold SlotFull
  rw [(nativeLabel_some E H).mp hi]
  exact Sum.inl_ne_inr

omit [NeZero N] in
private theorem initial_release_bound {ω : Ω} {i : Fin N}
    (hi : nativeLabel E H 0 ω = some i) :
    (E.observed.release () ω true : ℝ) ≤ nativeHit E H 0 ω := by
  have hg := (((fSched (H := H) E ω).search 0).attained _ _
    (nativeFocus_event E H hi)).2.2
  change 0 ≤ min _ ((nativeHit E H 0 ω : ℝ) - ↑(E.observed.release () ω true)) at hg
  exact sub_nonneg.mp (le_min_iff.mp hg).2

theorem nativeRelease_before (j : ℕ) (ω : Ω) :
    nativeRelease E H j ω ≤ nativeHit E H j ω := by
  cases hi : nativeLabel E H j ω with
  | none => rw [nativeHit_none E H hi]; exact nativeRelease_le E H j ω
  | some i =>
    cases j with
    | zero =>
      exact (min_le_right _ _).trans (by exact_mod_cast initial_release_bound E H hi)
    | succ k =>
      obtain ⟨l, hl⟩ := occupied_label E H
        (slotFull_down E (Nat.lt_succ_self k) ω (nativeLabel_full E H hi))
      have hs := nativeFocus_separated E H (Nat.lt_succ_self k) hl hi
      unfold nativeRelease
      apply (min_le_right _ _).trans
      have hp := E.observed.pause_positive () true
      exact_mod_cast (show (nativeHit E H k ω : ℝ) +
        (↑((E.observed.member ()).pause true).toNNReal : ℝ) ≤ nativeHit E H (k + 1) ω by
          simpa only [Real.coe_toNNReal _ hp.le] using hs)

theorem nativeHit_stopping (j : ℕ) :
    IsStoppingTime F (fun ω ↦ (nativeHit E H j ω : WithTop ℝ≥0)) := by
  convert (nSched H (j + 1) E).stopping ⟨j, Nat.lt_succ_self _⟩ using 2
  rename_i ω
  change (nativeHit E H j ω : WithTop ℝ≥0) =
    (nTime H (j + 1) E ⟨j, Nat.lt_succ_self _⟩ ω : WithTop ℝ≥0)
  unfold nativeHit nTime phaseHit SlotFull
  cases (fslot E H j ω).2 with
  | inl i => simp
  | inr u => cases u; simp only [ne_eq, not_true_eq_false, ite_false]

theorem nativeRelease_stopping (j : ℕ) :
    IsStoppingTime F (fun ω ↦ (nativeRelease E H j ω : WithTop ℝ≥0)) := by
  cases j with
  | zero =>
    intro t
    have hm : Measurable[F 0] (fun ω ↦ E.observed.release () ω true) :=
      (measurable_pi_apply true).comp (E.observed.release_measurable ())
    have hr : Measurable[F 0] (nativeRelease E H 0) := measurable_const.min hm
    have h : MeasurableSet[F 0] {ω | nativeRelease E H 0 ω ≤ t} :=
      measurableSet_le hr measurable_const
    exact F.mono zero_le _ (by simpa only [WithTop.coe_le_coe] using h)
  | succ j =>
    simpa only [nativeRelease, WithTop.coe_min, WithTop.coe_add] using
      (isStoppingTime_const F H).min
        (isStoppingTime_add_const (nativeHit_stopping E H j)
          ((E.observed.member ()).pause true).toNNReal)

theorem nativeLabel_known (j : ℕ) :
    Measurable[(nativeHit_stopping E H j).measurableSpace] (nativeLabel E H j) := by
  intro A hA
  refine ⟨?_, fun t ↦ ?_⟩
  · have hm := (measurable_phaseLabel.comp (measurable_fslot E H j))
    exact hm.mono (le_iSup F H) le_rfl hA
  · have hk := nativeHit_stopping E H j t
    by_cases ht : H ≤ t
    · have hm := (measurable_phaseLabel.comp (measurable_fslot E H j))
      exact (hm.mono (F.mono ht) le_rfl hA).inter hk
    · have htH : t ≤ H := (lt_of_not_ge ht).le
      have he : (nativeLabel E H j ⁻¹' A) ∩ {ω | (nativeHit E H j ω : WithTop ℝ≥0) ≤ t} =
          ((fun ω ↦ phaseLabel (fslot E t j ω)) ⁻¹' A) ∩
            {ω | (nativeHit E H j ω : WithTop ℝ≥0) ≤ t} := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
        constructor <;> rintro ⟨ha, hs⟩
        all_goals
          have hslot : fslot E t j ω = fslot E H j ω := by
            rw [fslot_prefix E htH]
            cases hl : nativeLabel E H j ω with
            | none =>
              exact False.elim (ht (by exact_mod_cast nativeHit_none E H hl ▸ hs))
            | some i =>
              have htime := nativeHit_slot E H (nativeLabel_full E H hl)
              simp only [slotTime, ← htime, Real.toNNReal_coe, hs, ite_true]
        · exact ⟨by rwa [hslot], hs⟩
        · exact ⟨by rw [hslot] at ha; exact ha, hs⟩
      rw [he]
      exact ((measurable_phaseLabel.comp (measurable_fslot E t j)) hA).inter hk

omit [NeZero N] in
theorem nativeHit_cap (j : ℕ) (ω : Ω)
    (hj : ⌊(H : ℝ) / (E.observed.member ()).pause true⌋₊ < j) :
    nativeHit E H j ω = H := by
  cases hl : nativeLabel E H j ω with
  | none => exact nativeHit_none E H hl
  | some i =>
    have hf := nativeLabel_full E H hl
    exact False.elim ((not_le_of_gt hj) (fslot_full E H j ω hf).choose_spec.2.2.2)

theorem release_enter_le_hit {j : ℕ} {ω : Ω} {i : Fin N}
    (hi : nativeLabel E H j ω = some i) :
    (E.observed.release () ω true : ℝ) ≤ nativeHit E H j ω := by
  by_cases hj : j = 0
  · subst j
    exact initial_release_bound E H hi
  obtain ⟨l, hl⟩ := occupied_label E H
    (slotFull_down E (Nat.pos_of_ne_zero hj) ω (nativeLabel_full E H hi))
  have hs := nativeFocus_separated E H (Nat.pos_of_ne_zero hj) hl hi
  linarith [initial_release_bound E H hl, E.observed.pause_positive () true]

omit [NeZero N] in
private theorem rawMode_formula {t : ℝ≥0} (ht : t ≤ H) (ω : Ω) (i : Fin N) :
    E.observed.rawMode t ω () i =
      max (if (t : ℝ) < E.observed.pulseRemaining () ω i then 1 else 0)
        (if ∃ k, nativeLabel E H k ω = some i ∧ nativeHit E H k ω ≤ t ∧
            (t : ℝ) < (nativeHit E H k ω : ℝ) + (E.observed.member ()).pause true
          then 1 else 0) := by
  have he : (∃ k, (fslot E H k ω).2 = Sum.inl i ∧
      (fslot E H k ω).1 ≤ (t : ℝ) ∧
      (t : ℝ) < (fslot E H k ω).1 + (E.observed.member ()).pause true) ↔
      ∃ k, nativeLabel E H k ω = some i ∧ nativeHit E H k ω ≤ t ∧
        (t : ℝ) < (nativeHit E H k ω : ℝ) + (E.observed.member ()).pause true := by
    constructor
    · rintro ⟨k, hl, h₁, h₂⟩
      have hl' : nativeLabel E H k ω = some i := (nativeLabel_some E H).mpr hl
      have hh := nativeHit_slot E H (nativeLabel_full E H hl')
      refine ⟨k, hl', ?_, by rwa [hh]⟩
      exact_mod_cast (show (nativeHit E H k ω : ℝ) ≤ (t : ℝ) by rwa [hh])
    · rintro ⟨k, hl, h₁, h₂⟩
      have hh := nativeHit_slot E H (nativeLabel_full E H hl)
      refine ⟨k, (nativeLabel_some E H).mp hl, ?_, ?_⟩
      · rw [← hh]
        exact_mod_cast h₁
      · rwa [← hh]
  rw [E.observed.rawMode_horizon ht ω]
  change residualPulse (E.observed.pulseRemaining () ω) ((E.observed.member ()).pause true)
      (E.observed.records H ω () true).val t i = _
  unfold residualPulse historyPulse
  change max _ (if ∃ k, (fslot E H k ω).2 = Sum.inl i ∧
      (fslot E H k ω).1 ≤ (t : ℝ) ∧
      (t : ℝ) < (fslot E H k ω).1 + (E.observed.member ()).pause true then 1 else 0) = _
  simp only [he]

section Modes

variable {enter : Ω → Option (Fin N)}
  (hpulse : ∀ ω i, E.observed.pulseRemaining () ω i =
    if enter ω = some i then E.observed.release () ω true else 0)

include hpulse in
theorem native_enterMode (ω : Ω) {t : ℝ≥0} (ht : t < nativeRelease E H 0 ω) :
    E.observed.rawMode t ω () = phaseMode (enter ω) := by
  have hH := ht.le.trans (nativeRelease_le E H 0 ω)
  have hr : (t : ℝ) < E.observed.release () ω true := by
    exact_mod_cast ht.trans_le (min_le_right _ _)
  funext i
  rw [rawMode_formula E H hH ω, hpulse, phaseMode]
  have hnot : ¬ ∃ k, nativeLabel E H k ω = some i ∧ nativeHit E H k ω ≤ t ∧
      (t : ℝ) < (nativeHit E H k ω : ℝ) + (E.observed.member ()).pause true := by
    rintro ⟨k, hk, hkt, -⟩
    exact (not_le_of_gt hr) ((release_enter_le_hit E H hk).trans (by exact_mod_cast hkt))
  by_cases hi : enter ω = some i <;> simp [hi, hr, hnot]

omit [NeZero N] in
include hpulse in
private theorem enter_not_live (ω : Ω) (i : Fin N) {t : ℝ≥0}
    (ht : nativeRelease E H 0 ω ≤ t) (hH : t < H) :
    ¬ (t : ℝ) < E.observed.pulseRemaining () ω i := by
  have ht' : E.observed.release () ω true ≤ t := by
    rcases min_le_iff.mp ht with he | he
    · exact False.elim (hH.not_ge he)
    · exact he
  rw [hpulse]
  by_cases hi : enter ω = some i
  · simp only [hi, ite_true]
    exact_mod_cast not_lt_of_ge ht'
  · simp [hi]

private theorem before_focus {ω : Ω} {t : ℝ≥0} {j k : ℕ} {i : Fin N}
    (ht : t < nativeHit E H j ω) (hk : j ≤ k) (hi : nativeLabel E H k ω = some i) :
    t < nativeHit E H k ω := by
  rcases hk.eq_or_lt with h | h
  · simpa only [h] using ht
  obtain ⟨l, hl⟩ := occupied_label E H (slotFull_down E h ω (nativeLabel_full E H hi))
  have hs := nativeFocus_separated E H h hl hi
  have h' : nativeHit E H j ω ≤ nativeHit E H k ω := by
    have hp := E.observed.pause_positive () true
    exact_mod_cast (show (nativeHit E H j ω : ℝ) ≤ nativeHit E H k ω by linarith)
  exact ht.trans_le h'

omit [NeZero N] in
private theorem previous_expired {ω : Ω} {t : ℝ≥0} {j k : ℕ} {i : Fin N}
    (ht : nativeRelease E H j ω ≤ t) (hH : t < H) (hk : k < j)
    (hi : nativeLabel E H k ω = some i) :
    (nativeHit E H k ω : ℝ) + (E.observed.member ()).pause true ≤ t := by
  cases j with
  | zero => omega
  | succ l =>
    have hrel : nativeHit E H l ω + ((E.observed.member ()).pause true).toNNReal ≤ t := by
      simp only [nativeRelease, min_le_iff] at ht
      exact ht.resolve_left hH.not_ge
    have hp := E.observed.pause_positive () true
    have h' : (nativeHit E H l ω : ℝ) + (E.observed.member ()).pause true ≤ t := by
      have := NNReal.coe_le_coe.mpr hrel
      simpa only [NNReal.coe_add, Real.coe_toNNReal _ hp.le] using this
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | rfl
    · cases hl : nativeLabel E H l ω with
      | none =>
        rw [nativeHit_none E H hl] at hrel
        exact False.elim (hH.not_ge (le_self_add.trans hrel))
      | some v =>
        have hs := nativeFocus_separated E H h hi hl
        linarith
    · exact h'

private theorem start_release_le {ω : Ω} {t : ℝ≥0} {j : ℕ}
    (ht : nativeRelease E H j ω ≤ t) (hH : t < H) :
    nativeRelease E H 0 ω ≤ t := by
  cases j with
  | zero => exact ht
  | succ j =>
    have hr : nativeHit E H j ω ≤ t := (nativeRelease_after E H j ω).trans ht
    cases hl : nativeLabel E H j ω with
    | none => exact False.elim (hH.not_ge (nativeHit_none E H hl ▸ hr))
    | some i =>
      have hb : E.observed.release () ω true ≤ nativeHit E H j ω := by
        exact_mod_cast release_enter_le_hit E H hl
      exact (min_le_right _ _).trans (hb.trans hr)

include hpulse in
theorem native_idleMode (ω : Ω) (j : ℕ) {t : ℝ≥0}
    (hlo : nativeRelease E H j ω ≤ t) (hhi : t < nativeHit E H j ω) :
    E.observed.rawMode t ω () = phaseMode none := by
  have hH := hhi.trans_le (nativeHit_le E H j ω)
  funext i
  rw [rawMode_formula E H hH.le ω,
    ite_eq_right (enter_not_live E H hpulse ω i (start_release_le E H hlo hH) hH)]
  have hn : ¬ ∃ k, nativeLabel E H k ω = some i ∧ nativeHit E H k ω ≤ t ∧
      (t : ℝ) < (nativeHit E H k ω : ℝ) + (E.observed.member ()).pause true := by
    rintro ⟨k, hk, ha, hb⟩
    rcases lt_or_ge k j with hjk | hjk
    · exact hb.not_ge (previous_expired E H hlo hH hjk hk)
    · exact (before_focus E H hhi hjk hk).not_ge ha
  simp [hn, phaseMode]

include hpulse in
theorem native_hotMode (ω : Ω) (j : ℕ) {t : ℝ≥0}
    (hlo : nativeHit E H j ω ≤ t) (hhi : t < nativeRelease E H (j + 1) ω) :
    E.observed.rawMode t ω () = phaseMode (nativeLabel E H j ω) := by
  have hH := hhi.trans_le (nativeRelease_le E H _ ω)
  cases hl : nativeLabel E H j ω with
  | none => exact False.elim (hH.not_ge (nativeHit_none E H hl ▸ hlo))
  | some l =>
    have hh : (t : ℝ) < (nativeHit E H j ω : ℝ) +
        (E.observed.member ()).pause true := by
      have hp := E.observed.pause_positive () true
      have ht := NNReal.coe_lt_coe.mpr
        (hhi.trans_le (min_le_right _ _))
      simpa only [NNReal.coe_add, Real.coe_toNNReal _ hp.le] using ht
    have hr : nativeRelease E H 0 ω ≤ t := start_release_le E H
      ((nativeRelease_before E H j ω).trans hlo) hH
    funext i
    rw [rawMode_formula E H hH.le ω,
      ite_eq_right (enter_not_live E H hpulse ω i hr hH), phaseMode]
    have he : (∃ k, nativeLabel E H k ω = some i ∧ nativeHit E H k ω ≤ t ∧
        (t : ℝ) < (nativeHit E H k ω : ℝ) + (E.observed.member ()).pause true) ↔
        some l = some i := by
      constructor
      · rintro ⟨k, hk, ha, hb⟩
        rcases lt_trichotomy k j with hjk | rfl | hjk
        · exact False.elim (hb.not_ge ((nativeFocus_separated E H hjk hk hl).trans
              (by exact_mod_cast hlo)))
        · exact hl.symm.trans hk
        · exact False.elim (hh.not_ge ((nativeFocus_separated E H hjk hl hk).trans
              (by exact_mod_cast ha)))
      · intro h
        rw [h] at hl
        exact ⟨j, hl, hlo, hh⟩
    rw [he]
    split_ifs <;> norm_num

end Modes
end
end MindFormal.A1553NativeStopping
