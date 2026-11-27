/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Native
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **The native focus record as a random schedule** (P3-12 §1.2, P3-61 C.3 (C7)). Focus events
are at least one pause apart, so by `H` there are at most `𝔫_H = 1 + ⌊H/ρ⌋` of them. Their times,
capped at `H` for absent slots, are stopping times, and their labels are known at their times: the
records up to a time are the records up to `H` censored at it. The native attention mode is the
mode of this schedule except at the finitely many pulse ends, so at almost every time. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory Set Filter GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure measurableEmbedding_nnrealCoe)
open scoped NNReal ENNReal Topology

theorem timeMeasure_singleton (a : ℝ≥0) : timeMeasure {a} = 0 := by
  rw [timeMeasure, measurableEmbedding_nnrealCoe.comap_apply, Set.image_singleton,
    Real.volume_singleton]

theorem ae_notMem_finite {F : Set ℝ≥0} (hF : F.Finite) (S : Set ℝ≥0) :
    ∀ᵐ t ∂(timeMeasure.restrict S), t ∉ F := by
  have h0 : timeMeasure F = 0 := by
    rw [← Set.biUnion_of_singleton F, measure_biUnion_null_iff hF.countable]
    exact fun a _ ↦ timeMeasure_singleton a
  refine ae_restrict_of_ae ?_
  rw [ae_iff]
  exact measure_mono_null (fun t ht ↦ not_not.mp ht) h0

variable {N n p q m k : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}

/-- Slot `j` of the focus record up to `t`. -/
def fslot (E : NExp hB N n p q) (t : ℝ≥0) (j : ℕ) (ω : Ω) : ActionSlot (Fin N) :=
  (E.observed.records t ω () true).val.val j

theorem measurable_fslot (E : NExp hB N n p q) (t : ℝ≥0) (j : ℕ) :
    Measurable[ℱ t] (fslot E t j) := by
  have hf : Measurable fun h : GroupClockHistories Unit (fun _ ↦ N) ↦ (h () true).val.val j :=
    (measurable_pi_apply j).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply true).comp (measurable_pi_apply ()))))
  exact hf.comp (E.observed.measurable_records t)

theorem fslot_prefix (E : NExp hB N n p q) {t H : ℝ≥0} (ht : t ≤ H) (j : ℕ) (ω : Ω) :
    fslot E t j ω = if slotTime (fslot E H j ω) ≤ (t : WithTop ℝ≥0) then fslot E H j ω
      else emptyActionSlot (Fin N) := by
  have h := congrArg (fun h : ClockHistories N ↦ (h true).val.val j)
    (E.observed.records_prefix ht ω ())
  rw [show fslot E t j ω = _ from h]
  exact censorHistory_val _ _ j

theorem fslot_full (E : NExp hB N n p q) (H : ℝ≥0) (j : ℕ) (ω : Ω)
    (hj : SlotFull (fslot E H j ω)) :
    ∃ i : Fin N, fslot E H j ω = ((fslot E H j ω).1, Sum.inl i) ∧ 0 ≤ (fslot E H j ω).1 ∧
      (fslot E H j ω).1 ≤ H ∧ j ≤ ⌊(H : ℝ) / (E.observed.member ()).pause true⌋₊ := by
  obtain ⟨pt, -, hp, h0, hH⟩ := carriedPathRecord_full (E.observed.member ()).reads
    (E.observed.member ()).pause (E.observed.pause_positive ()) (E.observed.release () ω)
    H.property _ true j hj
  have hidx := carriedPathRecord_full_index (E.observed.member ()).reads
    (E.observed.member ()).pause (E.observed.pause_positive ()) (E.observed.release () ω)
    H.property _ true j hj
  have hp' : fslot E H j ω = (pt.1, Sum.inl pt.2) := hp
  refine ⟨pt.2, by rw [hp'], ?_, ?_, hidx⟩
  · rw [hp']; exact h0
  · rw [hp']; exact hH

theorem fslot_chrono (E : NExp hB N n p q) (H : ℝ≥0) (ω : Ω) :
    ChronologicalHistory (E.observed.records H ω () true).val :=
  (E.observed.records H ω () true).property

/-! ### The native schedule -/

variable (H : ℝ≥0) (k : ℕ)

open Classical in
/-- The time of focus `j`, capped at `H`; `H` when there is none. -/
def nTime (E : NExp hB N n p q) (j : Fin k) (ω : Ω) : ℝ≥0 :=
  if SlotFull (fslot E H j ω) then min H (fslot E H j ω).1.toNNReal else H

/-- The label of focus `j`; `0` when there is none. -/
def nLabel [NeZero N] (E : NExp hB N n p q) (ω : Ω) (j : Fin k) : Fin N :=
  match (fslot E H j ω).2 with
  | .inl i => i
  | .inr _ => 0

theorem slotFull_fslot_iff (E : NExp hB N n p q) {t : ℝ≥0} (ht : t ≤ H) (j : ℕ) (ω : Ω) :
    SlotFull (fslot E t j ω) ↔ SlotFull (fslot E H j ω) ∧ (fslot E H j ω).1.toNNReal ≤ t := by
  rw [fslot_prefix E ht]
  split_ifs with h
  · simp only [slotTime, WithTop.coe_le_coe] at h
    exact ⟨fun hf ↦ ⟨hf, h⟩, fun hf ↦ hf.1⟩
  · simp only [slotTime, WithTop.coe_le_coe] at h
    simp only [SlotFull, emptyActionSlot, ne_eq, not_true_eq_false, false_iff, not_and]
    exact fun _ h' ↦ h h'

theorem nTime_of_full (E : NExp hB N n p q) {j : Fin k} {ω : Ω} (hj : SlotFull (fslot E H j ω)) :
    (nTime H k E j ω : ℝ) = (fslot E H j ω).1 := by
  obtain ⟨_, _, h0, hH, _⟩ := fslot_full E H j ω hj
  have hle : (fslot E H j ω).1.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr hH
  simp only [nTime, hj, ↓reduceIte, min_eq_right hle, Real.coe_toNNReal _ h0]

theorem nTime_le_iff (E : NExp hB N n p q) (j : Fin k) (ω : Ω) {t : ℝ≥0} (ht : t < H) :
    nTime H k E j ω ≤ t ↔ SlotFull (fslot E t j ω) := by
  rw [slotFull_fslot_iff H E ht.le]
  unfold nTime
  split_ifs with h
  · rw [min_le_iff, or_iff_right (not_le.mpr ht)]
    exact ⟨fun h' ↦ ⟨h, h'⟩, fun h' ↦ h'.2⟩
  · exact ⟨fun h' ↦ absurd h' (not_le.mpr ht), fun h' ↦ absurd h'.1 h⟩

theorem measurableSet_slotFull (E : NExp hB N n p q) (t : ℝ≥0) (j : ℕ) :
    MeasurableSet[ℱ t] {ω | SlotFull (fslot E t j ω)} := by
  have hs : MeasurableSet {x : ActionSlot (Fin N) | SlotFull x} :=
    (measurable_snd (measurableSet_singleton (Sum.inr ()))).compl
  exact measurable_fslot E t j hs

theorem measurableSet_slotLabel (E : NExp hB N n p q) (t : ℝ≥0) (j : ℕ) (i : Fin N) :
    MeasurableSet[ℱ t] {ω | (fslot E t j ω).2 = Sum.inl i} :=
  measurable_fslot E t j (measurable_snd (measurableSet_singleton (Sum.inl i)))

/-- **The native focus schedule.** -/
def nSched [NeZero N] (E : NExp hB N n p q) : RSched ℱ H k N where
  time := nTime H k E
  time_le j ω := by
    unfold nTime
    split_ifs
    exacts [min_le_left _ _, le_rfl]
  label := nLabel H k E
  stopping j := by
    intro t
    by_cases ht : t < H
    · have he : {ω | ((nTime H k E j ω : ℝ≥0) : WithTop ℝ≥0) ≤ t} =
          {ω | SlotFull (fslot E t j ω)} := by
        ext ω
        simp only [mem_ofPred_eq, WithTop.coe_le_coe]
        exact nTime_le_iff H k E j ω ht
      rw [he]
      exact measurableSet_slotFull E t j
    · have he : {ω | ((nTime H k E j ω : ℝ≥0) : WithTop ℝ≥0) ≤ t} = univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true, WithTop.coe_le_coe]
        refine le_trans ?_ (not_lt.mp ht)
        unfold nTime
        split_ifs
        exacts [min_le_left _ _, le_rfl]
      rw [he]
      exact @MeasurableSet.univ _ (ℱ t)
  known j i t := by
    by_cases ht : t < H
    · have he : {ω | nLabel H k E ω j = i} ∩ {ω | nTime H k E j ω ≤ t} =
          {ω | (fslot E t j ω).2 = Sum.inl i} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, nTime_le_iff H k E j ω ht]
        rw [fslot_prefix E ht.le]
        split_ifs with h
        · simp only [nLabel]
          rcases hsl : (fslot E H j ω).2 with i' | u
          · constructor
            · rintro ⟨hl, _⟩
              rw [← hl]
            · intro h'
              exact ⟨Sum.inl_injective h', fun hc ↦ by rw [hsl] at hc; exact Sum.inl_ne_inr hc⟩
          · constructor
            · rintro ⟨_, hf⟩
              exact absurd (hsl.trans (by cases u; rfl)) hf
            · intro h'
              exact absurd h' Sum.inr_ne_inl
        · simp only [emptyActionSlot, reduceCtorEq, iff_false, not_and]
          intro _ hf
          simp [SlotFull] at hf
      rw [he]
      exact measurableSet_slotLabel E t j i
    · have he : {ω | nLabel H k E ω j = i} ∩ {ω | nTime H k E j ω ≤ t} =
          {ω | (fslot E H j ω).2 = Sum.inl i} ∪
            ({ω | (fslot E H j ω).2 = Sum.inr ()} ∩ {_ω | i = 0}) := by
        ext ω
        have htH : nTime H k E j ω ≤ t := by
          refine le_trans ?_ (not_lt.mp ht)
          unfold nTime
          split_ifs
          exacts [min_le_left _ _, le_rfl]
        simp only [mem_inter_iff, mem_ofPred_eq, htH, and_true, mem_union, nLabel]
        cases (fslot E H j ω).2 with
        | inl i' => simp [eq_comm]
        | inr u => simp [eq_comm]
      rw [he]
      exact ℱ.mono (not_lt.mp ht) _ ((measurableSet_slotLabel E H j i).union
        ((measurable_fslot E H j (measurable_snd (measurableSet_singleton (Sum.inr ())))).inter
          (MeasurableSet.const _)))

/-- **The native attention mode is the native schedule's mode at almost every time.** -/
theorem rawMode_eq_nSched_mode [NeZero N] (E : NExp hB N n p q)
    (hpulse : ∀ ω i, E.observed.pulseRemaining () ω i = 0) {ρ : ℝ≥0}
    (hρ : (E.observed.member ()).pause true = ρ) (hk : ⌊(H : ℝ) / ρ⌋₊ < k) (ω : Ω) :
    ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 H)),
      E.observed.rawMode t ω () = (nSched H k E).mode ρ (t, ω) := by
  classical
  set F : Set ℝ≥0 := ⋃ j : Fin k, {nTime H k E j ω, nTime H k E j ω + ρ}
  have hF : F.Finite := finite_iUnion fun j ↦ (finite_singleton _).insert _
  filter_upwards [ae_notMem_finite hF (Ioc 0 H), ae_restrict_mem measurableSet_Ioc] with t htF htH
  have hnot : ∀ j : Fin k, t ≠ nTime H k E j ω ∧ t ≠ nTime H k E j ω + ρ := fun j ↦ by
    have h := fun h' ↦ htF (mem_iUnion.mpr ⟨j, h'⟩)
    simp only [mem_insert_iff, mem_singleton_iff] at h
    exact ⟨fun h1 ↦ h (Or.inl h1), fun h2 ↦ h (Or.inr h2)⟩
  rw [E.observed.rawMode_horizon htH.2 ω]
  funext i
  have hres : residualPulse (E.observed.pulseRemaining () ω) ((E.observed.member ()).pause true)
      (E.observed.records H ω () true).val t i =
        historyPulse ((E.observed.member ()).pause true)
          (E.observed.records H ω () true).val t i := by
    unfold residualPulse
    rw [hpulse ω i]
    have h0 : ¬ ((t : ℝ) < ((0 : ℝ≥0) : ℝ)) := by simp
    rw [ite_eq_right h0]
    rcases historyPulse_binary ((E.observed.member ()).pause true)
      (E.observed.records H ω () true).val t i with h | h
    · rw [h]; simp
    · rw [mem_singleton_iff] at h; rw [h]; norm_num
  change residualPulse (E.observed.pulseRemaining () ω) ((E.observed.member ()).pause true)
    (E.observed.records H ω () true).val t i = _
  rw [hres, hρ]
  have hiff : (∃ kk, ((E.observed.records H ω () true).val.val kk).2 = Sum.inl i ∧
      ((E.observed.records H ω () true).val.val kk).1 ≤ t ∧
        (t : ℝ) < ((E.observed.records H ω () true).val.val kk).1 + ρ) ↔
      (nSched H k E).mode ρ (t, ω) i = 1 := by
    rw [RSched.mode_eq_one_iff]
    constructor
    · rintro ⟨kk, hl, h1, h2⟩
      have hfull : SlotFull (fslot E H kk ω) := by
        change ((fslot E H kk ω).2 ≠ Sum.inr ())
        rw [show (fslot E H kk ω).2 = Sum.inl i from hl]
        exact Sum.inl_ne_inr
      obtain ⟨_, _, _, _, hidx⟩ := fslot_full E H kk ω hfull
      rw [hρ] at hidx
      set j : Fin k := ⟨kk, lt_of_le_of_lt hidx hk⟩
      have hjt : (nTime H k E j ω : ℝ) = (fslot E H kk ω).1 := nTime_of_full H k E hfull
      refine ⟨j, ?_, ?_, ?_⟩
      · change nLabel H k E ω j = i
        simp only [nLabel]
        rw [show (fslot E H j ω).2 = Sum.inl i from hl]
      · have hne := (hnot j).1
        have hle : (nTime H k E j ω : ℝ) ≤ t := by rw [hjt]; exact h1
        exact lt_of_le_of_ne (by exact_mod_cast hle) (Ne.symm hne)
      · have hlt : (t : ℝ) < (nTime H k E j ω : ℝ) + ρ := by rw [hjt]; exact h2
        exact_mod_cast hlt.le
    · rintro ⟨j, hl, h1, h2⟩
      by_cases hfull : SlotFull (fslot E H j ω)
      · obtain ⟨i', hi', _, _, _⟩ := fslot_full E H j ω hfull
        have hjt : (nTime H k E j ω : ℝ) = (fslot E H j ω).1 := nTime_of_full H k E hfull
        have hli : i' = i := by
          have h := hl
          change nLabel H k E ω j = i at h
          simp only [nLabel] at h
          rw [show (fslot E H j ω).2 = Sum.inl i' from congrArg Prod.snd hi'] at h
          exact h
        refine ⟨j, ?_, ?_, ?_⟩
        · rw [show ((E.observed.records H ω () true).val.val j) = fslot E H j ω from rfl,
            congrArg Prod.snd hi', hli]
        · rw [show ((E.observed.records H ω () true).val.val j) = fslot E H j ω from rfl, ← hjt]
          exact_mod_cast h1.le
        · rw [show ((E.observed.records H ω () true).val.val j) = fslot E H j ω from rfl, ← hjt]
          have hne := (hnot j).2
          have hle : t ≤ nTime H k E j ω + ρ := h2
          exact_mod_cast lt_of_le_of_ne hle hne
      · have hjH : nTime H k E j ω = H := by simp [nTime, hfull]
        have h1' : nTime H k E j ω < t := h1
        rw [hjH] at h1'
        exact absurd htH.2 (not_le.mpr h1')
  rcases historyPulse_binary ρ (E.observed.records H ω () true).val t i with h | h
  · rw [h]
    rcases schedMode_binary H ρ ((nSched H k E).label ω) ((nSched H k E).times ω) t i with h' | h'
    · exact h'.symm
    · have h1 : (nSched H k E).mode ρ (t, ω) i = 1 := h'
      have := hiff.mpr h1
      simp only [historyPulse, this, ↓reduceIte] at h
      norm_num at h
  · rw [mem_singleton_iff] at h
    rw [h]
    have hex : ∃ kk, ((E.observed.records H ω () true).val.val kk).2 = Sum.inl i ∧
        ((E.observed.records H ω () true).val.val kk).1 ≤ t ∧
          (t : ℝ) < ((E.observed.records H ω () true).val.val kk).1 + ρ := by
      by_contra hc
      simp only [historyPulse, hc, ↓reduceIte] at h
      norm_num at h
    exact (hiff.mp hex).symm

end
end MindFormal.A1067NativeFlowKernel
