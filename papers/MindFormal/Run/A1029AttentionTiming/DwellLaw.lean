/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1029AttentionTiming.Clock
import MindFormal.Tools.A1029AttentionTiming.Survival
import MindFormal.Run.PhysicalBrownianRun
import MindFormal.Run.PhysicalCoupledUniqueness
set_option linter.style.header false

/-! Paper 2, attention timing: the native dwell count of a run as a random variable. Its
measurability comes from the run's adapted native records, so the survival law (3) applies to it
under any probability law concentrated on the selection, in particular every conditional law. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A global native event is a qualifying winner of its open race. -/
theorem run_wins_of_event (G : PhysicalGlobalData N n T Λ) {j : ℕ} {s : ℝ} {l : Fin N}
    (he : G.event true j = some (s, l)) : NativeWinner (focusGuard G s) (focusScore G s) l :=
  wins_of_event (G.native (s.toNNReal : ℝ) true) (native_of_event G he (Real.le_coe_toNNReal s))

/-- The dwell count after slot `k`, when slot `k` selects `i`; zero otherwise. -/
def slotDwell (G : PhysicalGlobalData N n T Λ) (k : ℕ) (i : Fin N) : ℕ∞ :=
  (G.event true k).elim 0 (fun p ↦ if p.2 = i then dwellCount G p.1 i else 0)

/-- The time of slot `k` (zero when absent). -/
def slotTime (G : PhysicalGlobalData N n T Λ) (k : ℕ) : ℝ :=
  (G.event true k).elim 0 (fun p ↦ p.1)

/-- `N > m` exactly when the selection at slot `k` is followed by `m` consecutive reselections
of `i` at spacing `ρ`. -/
theorem slotDwell_gt_iff (G : PhysicalGlobalData N n T Λ) (k : ℕ) (i : Fin N) (m : ℕ) :
    (m : ℕ∞) < slotDwell G k i ↔
      ∃ t, ∀ ℓ ≤ m, G.event true (k + ℓ) = some (t + ℓ * G.pause true, i) := by
  constructor
  · intro h
    cases hk : G.event true k with
    | none => simp [slotDwell, hk] at h
    | some p =>
      obtain ⟨t, j⟩ := p
      by_cases hj : j = i
      · subst hj
        simp only [slotDwell, hk, Option.elim, ite_true] at h
        refine ⟨t, fun ℓ hℓ ↦ run_reselect G hk (lt_of_le_of_lt ?_ h)⟩
        exact_mod_cast hℓ
      · simp [slotDwell, hk, hj] at h
  · rintro ⟨t, ht⟩
    have hk : G.event true k = some (t, i) := by simpa using ht 0 (Nat.zero_le m)
    simp only [slotDwell, hk, Option.elim, ite_true]
    have hwin : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → releaseWins G t i ℓ :=
      fun ℓ _ hℓ ↦ run_wins_of_event G (ht ℓ hℓ)
    rcases dwellCount_spec G t i with ⟨h, -⟩ | ⟨M, hM, hM1, hf, -⟩
    · rw [h]; exact ENat.natCast_lt_top m
    · rw [hM, Nat.cast_lt]
      by_contra hle
      exact hf (hwin M hM1 (not_lt.mp hle))

/-- On a selection of `i` at slot `k`, the uninterrupted pulse is `ρ` times the slot dwell. -/
theorem slot_pulseDwell (G : PhysicalGlobalData N n T Λ) {k : ℕ} {t : ℝ} {i : Fin N}
    (hk : G.event true k = some (t, i)) :
    slotTime G k = t ∧ 1 ≤ slotDwell G k i ∧
      pulseDwell G (slotTime G k) i = ENNReal.ofReal (G.pause true) * slotDwell G k i := by
  have ht : slotTime G k = t := by simp [slotTime, hk]
  have hd : slotDwell G k i = dwellCount G t i := by simp [slotDwell, hk]
  refine ⟨ht, ?_, by rw [ht, hd]; exact pulseDwell_eq G hk⟩
  rw [hd]
  rcases dwellCount_spec G t i with ⟨h, -⟩ | ⟨M, hM, hM1, -, -⟩
  · rw [h]; exact le_top
  · rw [hM]; exact_mod_cast hM1

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- Slot `k` of the run's retained native record on horizon `H`. -/
def slotRecord (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (k : ℕ) (ω : Ω) :
    ActionSlot (Fin N) :=
  (((S.globalData ω).toFinite H).coupledHistory true).val.val k

theorem slotRecord_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (k : ℕ) :
    Measurable (slotRecord S H k) := by
  have hm := (physicalBrownian_adapted_stopping S).2.1 H
  exact ((measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply true).comp hm)))).mono
      (S.filtration.le H) le_rfl

theorem slotRecord_eq (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (k : ℕ) (ω : Ω) :
    slotRecord S H k ω = (((S.globalData ω).native H true).search k).event.elim
      (emptyActionSlot (Fin N)) (fun p ↦ (p.1, Sum.inl p.2)) := by
  have hh := (physical_coupled_solution ((S.globalData ω).toFinite H)).2 true
  unfold slotRecord
  rw [hh]
  change (match (S.globalData ω).finiteEvent H true k with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1, Sum.inl p.2)) = _
  rw [← physicalGlobal_native_event]
  cases he : (((S.globalData ω).native H true).search k).event <;> rfl

theorem slotRecord_label (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (k : ℕ) (ω : Ω)
    (i : Fin N) :
    (slotRecord S H k ω).2 = Sum.inl i ↔
      ((((S.globalData ω).native H true).search k).event.map Prod.snd) = some i := by
  rw [slotRecord_eq]
  cases (((S.globalData ω).native H true).search k).event with
  | none => simp [emptyActionSlot]
  | some p => simp

/-- The selection-and-reselection event `{N > m}` is measurable. -/
theorem slotDwell_gt_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    (m : ℕ) : MeasurableSet {ω | (m : ℕ∞) < slotDwell (S.globalData ω) k i} := by
  have hρ : ∀ ω, (S.globalData ω).pause true = S.pause true := fun _ ↦ rfl
  have hset : {ω | (m : ℕ∞) < slotDwell (S.globalData ω) k i} =
      ⋃ H : ℕ, {ω | ∀ ℓ ≤ m, (slotRecord S H (k + ℓ) ω).2 = Sum.inl i ∧
        (slotRecord S H (k + ℓ) ω).1 = (slotRecord S H k ω).1 + ℓ * S.pause true} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, slotDwell_gt_iff, hρ]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨H, hH⟩ := exists_nat_ge (t + m * S.pause true)
      have hρp := S.pause_pos true
      refine ⟨H, fun ℓ hℓ ↦ ?_⟩
      have hle : t + ℓ * S.pause true ≤ ((H : ℝ≥0) : ℝ) := by
        have : (ℓ : ℝ) ≤ m := by exact_mod_cast hℓ
        push_cast
        nlinarith
      have hev := native_of_event (S.globalData ω) (ht ℓ hℓ) (H := (H : ℝ≥0)) hle
      have h0 := ht 0 (Nat.zero_le m)
      simp only [add_zero, Nat.cast_zero, zero_mul] at h0
      have hev0 := native_of_event (S.globalData ω) h0 (H := (H : ℝ≥0))
        (by have : (0 : ℝ) ≤ ℓ * S.pause true := by positivity
            linarith)
      have r1 : slotRecord S H (k + ℓ) ω = (t + ℓ * S.pause true, Sum.inl i) := by
        rw [slotRecord_eq, hev]; rfl
      have r0 : slotRecord S H k ω = (t, Sum.inl i) := by
        rw [slotRecord_eq, hev0]; rfl
      rw [r1, r0]
      exact ⟨rfl, rfl⟩
    · rintro ⟨H, hH⟩
      refine ⟨(slotRecord S H k ω).1, fun ℓ hℓ ↦ ?_⟩
      obtain ⟨hl, ht⟩ := hH ℓ hℓ
      rw [slotRecord_eq S H (k + ℓ) ω] at hl ht
      cases he : (((S.globalData ω).native ((H : ℝ≥0) : ℝ) true).search (k + ℓ)).event with
      | none => rw [he] at hl; simp [emptyActionSlot] at hl
      | some p =>
        obtain ⟨s, l⟩ := p
        rw [he] at hl ht
        simp only [Option.elim, Sum.inl.injEq] at hl ht
        subst hl
        rw [← ht]
        exact event_of_native (S.globalData ω) he
  rw [hset]
  refine MeasurableSet.iUnion fun H ↦ ?_
  have hset' : {ω | ∀ ℓ ≤ m, (slotRecord S H (k + ℓ) ω).2 = Sum.inl i ∧
      (slotRecord S H (k + ℓ) ω).1 = (slotRecord S H k ω).1 + ℓ * S.pause true} =
      ⋂ ℓ ∈ Finset.range (m + 1), ({ω | (slotRecord S H (k + ℓ) ω).2 = Sum.inl i} ∩
        {ω | (slotRecord S H (k + ℓ) ω).1 = (slotRecord S H k ω).1 + ℓ * S.pause true}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_inter_iff]
    exact ⟨fun h ℓ hℓ ↦ h ℓ (by omega), fun h ℓ hℓ ↦ h ℓ (by omega)⟩
  rw [hset']
  refine Finset.measurableSet_biInter _ fun ℓ _ ↦ MeasurableSet.inter ?_ ?_
  · have hs : MeasurableSet ({Sum.inl i} : Set (Fin N ⊕ Unit)) := by
      rw [← Set.image_singleton]; exact MeasurableSet.inl_image (measurableSet_singleton i)
    exact (measurable_snd.comp (slotRecord_measurable S H (k + ℓ))) hs
  · exact measurableSet_eq_fun (measurable_fst.comp (slotRecord_measurable S H (k + ℓ)))
      ((measurable_fst.comp (slotRecord_measurable S H k)).add_const _)

/-- The run's dwell count after slot `k` is a measurable random variable. -/
theorem slotDwell_measurable (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N) :
    Measurable (fun ω ↦ slotDwell (S.globalData ω) k i) := by
  apply measurable_to_countable'
  intro d
  induction d using ENat.recTopCoe with
  | top =>
    have : (fun ω ↦ slotDwell (S.globalData ω) k i) ⁻¹' {⊤} =
        ⋂ m : ℕ, {ω | (m : ℕ∞) < slotDwell (S.globalData ω) k i} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨fun h m ↦ h ▸ ENat.natCast_lt_top m, fun h ↦ ?_⟩
      generalize slotDwell (S.globalData ω) k i = d at h ⊢
      induction d using ENat.recTopCoe with
      | top => rfl
      | coe d => exact absurd (h d) (lt_irrefl _)
    rw [this]
    exact MeasurableSet.iInter fun m ↦ slotDwell_gt_measurable S k i m
  | coe m =>
    cases m with
    | zero =>
      have : (fun ω ↦ slotDwell (S.globalData ω) k i) ⁻¹' {((0 : ℕ) : ℕ∞)} =
          {ω | ((0 : ℕ) : ℕ∞) < slotDwell (S.globalData ω) k i}ᶜ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq, not_lt,
          Nat.cast_zero, nonpos_iff_eq_zero]
      rw [this]
      exact (slotDwell_gt_measurable S k i 0).compl
    | succ m =>
      have : (fun ω ↦ slotDwell (S.globalData ω) k i) ⁻¹' {((m + 1 : ℕ) : ℕ∞)} =
          {ω | (m : ℕ∞) < slotDwell (S.globalData ω) k i} \
            {ω | ((m + 1 : ℕ) : ℕ∞) < slotDwell (S.globalData ω) k i} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq, not_lt]
        constructor
        · intro h
          rw [h]
          exact ⟨by exact_mod_cast Nat.lt_succ_self m, le_rfl⟩
        · rintro ⟨h1, h2⟩
          have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ slotDwell (S.globalData ω) k i := by
            push_cast; exact (ENat.add_one_le_iff (ENat.natCast_ne_top m)).mpr h1
          exact le_antisymm h2 h3
      rw [this]
      exact (slotDwell_gt_measurable S k i m).diff (slotDwell_gt_measurable S k i (m + 1))

/-- **(3) on the run.** Under any probability law concentrated on a selection of `i` at slot `k`
(the ground law conditioned on that selection and on any further entering information is one),
the run's dwell count is a measurable `N ≥ 1`, and the mean uninterrupted pulse is `ρ Σ Pr(N > m)`,
possibly infinite. -/
theorem slot_mean_dwell (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hsel : ∀ᵐ ω ∂P, ∃ t, (S.globalData ω).event true k = some (t, i)) :
    Measurable (fun ω ↦ slotDwell (S.globalData ω) k i) ∧
    (∀ᵐ ω ∂P, 1 ≤ slotDwell (S.globalData ω) k i) ∧
    ∫⁻ ω, pulseDwell (S.globalData ω) (slotTime (S.globalData ω) k) i ∂P =
      ENNReal.ofReal (S.pause true) *
        ∑' m, survival P (fun ω ↦ slotDwell (S.globalData ω) k i) m := by
  have hD := slotDwell_measurable S k i
  have h1 : ∀ᵐ ω ∂P, 1 ≤ slotDwell (S.globalData ω) k i := by
    filter_upwards [hsel] with ω ⟨t, ht⟩
    exact (slot_pulseDwell _ ht).2.1
  refine ⟨hD, h1, ?_⟩
  rw [← mean_eq P hD]
  apply lintegral_congr_ae
  filter_upwards [hsel] with ω ⟨t, ht⟩
  exact (slot_pulseDwell _ ht).2.2

end
end MindFormal.A1029AttentionTiming
