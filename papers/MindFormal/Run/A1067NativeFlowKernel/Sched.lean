/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1067NativeFlowKernel.Version
set_option linter.style.header false
set_option linter.unusedSectionVars false

/-! **Random attention schedules** (P3-61 C.2, the restart property). A random schedule has `k`
focus times in `[0, H]`, each a stopping time, and labels known at their times. Its attention mode
is predictable: each pulse `(t_j, t_j + ρ]` with label `ℓ` is the predictable set between two
stopping times. Rounding the times up to the dyadic grid of mesh `2⁻ⁿ` (and capping at `H`) gives
random schedules with finitely many values, at distance at most `2⁻ⁿ` in every time. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory Set GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology

variable {N n p q k : ℕ}

/-! ### Parameters from their parts -/

/-- The flow parameter with a given start, stimulus and focus times. -/
def mkPar (s : St N n p q) (z : ℝ) (t : Fin k → ℝ) : Par N n p q k :=
  WithLp.toLp 2 (Sum.elim s (Sum.elim (fun _ ↦ z) t))

@[simp] theorem parS_mkPar (s : St N n p q) (z : ℝ) (t : Fin k → ℝ) :
    parS (mkPar s z t) = s := rfl

@[simp] theorem parZ_mkPar (s : St N n p q) (z : ℝ) (t : Fin k → ℝ) :
    parZ (mkPar s z t) = z := rfl

@[simp] theorem parT_mkPar (s : St N n p q) (z : ℝ) (t : Fin k → ℝ) :
    parT (mkPar s z t) = t := rfl

theorem mkPar_parts (θ : Par N n p q k) : mkPar (parS θ) (parZ θ) (parT θ) = θ := by
  ext i
  rcases i with c | (u | j)
  · rfl
  · rfl
  · rfl

/-- **The parameter is Lipschitz in its parts.** -/
theorem dist_mkPar_le (s s' : St N n p q) (z z' : ℝ) (t t' : Fin k → ℝ) :
    dist (mkPar s z t) (mkPar s' z' t') ≤
      Fintype.card (ParIdx N n p q k) * max (dist s s') (max (dist z z') (dist t t')) := by
  have hL := (PiLp.lipschitzWith_toLp 2 (fun _ : ParIdx N n p q k ↦ ℝ)).dist_le_mul
    (Sum.elim s (Sum.elim (fun _ ↦ z) t)) (Sum.elim s' (Sum.elim (fun _ ↦ z') t'))
  have hcard : ((Fintype.card (ParIdx N n p q k) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ) ≤
      Fintype.card (ParIdx N n p q k) := by
    push_cast
    have h1 : (1 : ℝ) ≤ Fintype.card (ParIdx N n p q k) := by
      exact_mod_cast Fintype.card_pos (α := ParIdx N n p q k)
    refine Real.rpow_le_self_of_one_le h1 ?_
    norm_num
  have hd : dist (Sum.elim s (Sum.elim (fun _ ↦ z) t) : ParIdx N n p q k → ℝ)
      (Sum.elim s' (Sum.elim (fun _ ↦ z') t')) ≤ max (dist s s') (max (dist z z') (dist t t')) := by
    refine (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).mpr fun i ↦ ?_
    rcases i with c | (u | j)
    · exact (dist_le_pi_dist s s' c).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((dist_le_pi_dist t t' j).trans (le_max_right _ _)).trans (le_max_right _ _)
  exact hL.trans (mul_le_mul hcard hd dist_nonneg (by positivity))

theorem continuous_mkPar :
    Continuous fun x : St N n p q × ℝ × (Fin k → ℝ) ↦ mkPar x.1 x.2.1 x.2.2 := by
  refine (PiLp.lipschitzWith_toLp 2 (fun _ : ParIdx N n p q k ↦ ℝ)).continuous.comp ?_
  refine continuous_pi fun i ↦ ?_
  rcases i with c | (u | j)
  · exact (continuous_apply c).comp continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)

/-! ### Random schedules -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}

/-- **A random schedule** of `k` foci on `[0, H]`: stopping times and labels known at their
    times. -/
structure RSched (ℱ : Filtration ℝ≥0 mΩ) (H : ℝ≥0) (k N : ℕ) where
  time : Fin k → Ω → ℝ≥0
  time_le : ∀ j ω, time j ω ≤ H
  label : Ω → Fin k → Fin N
  stopping : ∀ j, IsStoppingTime ℱ (fun ω ↦ (time j ω : WithTop ℝ≥0))
  known : ∀ j i (t : ℝ≥0), MeasurableSet[ℱ t] ({ω | label ω j = i} ∩ {ω | time j ω ≤ t})

/-- The real focus times of a random schedule at a sample. -/
def RSched.times {H : ℝ≥0} (S : RSched ℱ H k N) (ω : Ω) : Fin k → ℝ := fun j ↦ S.time j ω

theorem pulseStart_of_le {H : ℝ≥0} {t : ℝ≥0} (ht : t ≤ H) : pulseStart H (t : ℝ) = t := by
  simp [pulseStart, ht]

/-- A stopping time plus a constant is a stopping time. -/
theorem isStoppingTime_add_const {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (ρ : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ τ ω + ρ) := by
  intro t
  by_cases hρ : ρ ≤ t
  · have he : {ω | τ ω + ρ ≤ t} = {ω | τ ω ≤ ((t - ρ : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [mem_ofPred_eq]
      cases τ ω with
      | top => exact ⟨fun h ↦ absurd (top_le_iff.mp (le_trans le_self_add h)) WithTop.coe_ne_top,
          fun h ↦ absurd (top_le_iff.mp h) WithTop.coe_ne_top⟩
      | coe a =>
        norm_cast
        exact (le_tsub_iff_right hρ).symm
    rw [he]
    exact ℱ.mono tsub_le_self _ (hτ (t - ρ))
  · have he : {ω | τ ω + ρ ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      cases τ ω with
      | top => exact fun h ↦ WithTop.coe_ne_top (top_le_iff.mp (le_trans le_self_add h))
      | coe a =>
        norm_cast
        intro h
        exact hρ (le_trans le_add_self h)
    rw [he]
    exact @MeasurableSet.empty _ (ℱ t)

open Classical in
/-- The time of focus `j` when its label is `i`, and never otherwise. -/
def RSched.labelTime {H : ℝ≥0} (S : RSched ℱ H k N) (j : Fin k) (i : Fin N) (ω : Ω) :
    WithTop ℝ≥0 :=
  if S.label ω j = i then (S.time j ω : WithTop ℝ≥0) else ⊤

theorem RSched.isStoppingTime_labelTime {H : ℝ≥0} (S : RSched ℱ H k N) (j : Fin k) (i : Fin N) :
    IsStoppingTime ℱ (S.labelTime j i) := by
  intro t
  have he : {ω | S.labelTime j i ω ≤ t} = {ω | S.label ω j = i} ∩ {ω | S.time j ω ≤ t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, RSched.labelTime]
    split_ifs with h
    · simp only [h, true_and]
      norm_cast
    · simp only [h, false_and, iff_false]
      exact fun h' ↦ WithTop.coe_ne_top (top_le_iff.mp h')
  rw [he]
  exact S.known j i t

/-- The attention mode of a random schedule. -/
def RSched.mode {H : ℝ≥0} (ρ : ℝ≥0) (S : RSched ℱ H k N) (z : ℝ≥0 × Ω) : Fin N → ℝ :=
  schedMode H ρ (S.label z.2) (S.times z.2) z.1

theorem RSched.mode_eq_one_iff {H ρ : ℝ≥0} (S : RSched ℱ H k N) (z : ℝ≥0 × Ω) (i : Fin N) :
    S.mode ρ z i = 1 ↔ ∃ j, S.label z.2 j = i ∧ S.time j z.2 < z.1 ∧ z.1 ≤ S.time j z.2 + ρ := by
  classical
  have hp : ∀ j, pulse H ρ (S.times z.2 j) = Ioc (S.time j z.2) (S.time j z.2 + ρ) := fun j ↦ by
    simp only [pulse, RSched.times, pulseStart_of_le (S.time_le j z.2)]
  simp only [RSched.mode, schedMode, hp]
  split_ifs with h
  · simp only [true_iff]
    obtain ⟨j, hj, hr⟩ := h
    exact ⟨j, hj, hr.1, hr.2⟩
  · simp only [zero_ne_one, false_iff]
    rintro ⟨j, hj, h1, h2⟩
    exact h ⟨j, hj, h1, h2⟩

theorem RSched.mem_pulseSet {H : ℝ≥0} (ρ : ℝ≥0) (S : RSched ℱ H k N) (j : Fin k) (i : Fin N)
    (z : ℝ≥0 × Ω) :
    z ∈ stopSet (fun ω ↦ S.labelTime j i ω + ρ) \ stopSet (S.labelTime j i) ↔
      S.label z.2 j = i ∧ S.time j z.2 < z.1 ∧ z.1 ≤ S.time j z.2 + ρ := by
  simp only [mem_sdiff, stopSet, mem_ofPred_eq, RSched.labelTime]
  by_cases h : S.label z.2 j = i
  · simp only [h, ite_true, true_and]
    norm_cast
    rw [not_le]
    exact and_comm
  · simp only [h, ite_false, false_and, iff_false, not_and, not_not]
    exact fun _ ↦ le_top

/-- **The mode of a random schedule is predictable.** -/
theorem RSched.measurable_mode {H : ℝ≥0} (ρ : ℝ≥0) (S : RSched ℱ H k N) :
    Measurable[ℱ.predictable] (S.mode ρ) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hset : MeasurableSet {z : ℝ≥0 × Ω | S.mode ρ z i = 1} := by
    have he : {z : ℝ≥0 × Ω | S.mode ρ z i = 1} = ⋃ j, (stopSet (fun ω ↦ S.labelTime j i ω + ρ) \
        stopSet (S.labelTime j i)) := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, S.mem_pulseSet ρ]
      exact S.mode_eq_one_iff z i
    rw [he]
    exact MeasurableSet.iUnion fun j ↦
      (measurableSet_stopSet (isStoppingTime_add_const (S.isStoppingTime_labelTime j i) ρ)).diff
        (measurableSet_stopSet (S.isStoppingTime_labelTime j i))
  have hbin : ∀ z, S.mode ρ z i = if z ∈ {z : ℝ≥0 × Ω | S.mode ρ z i = 1} then 1 else 0 := by
    intro z
    rcases schedMode_binary H ρ (S.label z.2) (S.times z.2) z.1 i with h | h
    · have h' : S.mode ρ z i = 0 := h
      simp [h']
    · have h' : S.mode ρ z i = 1 := h
      simp [h']
  rw [show (fun z ↦ S.mode ρ z i) = fun z ↦
    if z ∈ {z : ℝ≥0 × Ω | S.mode ρ z i = 1} then (1 : ℝ) else 0 from funext hbin]
  exact Measurable.ite hset measurable_const measurable_const

/-! ### Dyadic rounding -/

/-- Rounding up to the dyadic grid of mesh `2⁻ⁿ`, capped at `H`. -/
def dyUp (H : ℝ≥0) (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  min H ((⌈(t : ℝ) * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n)

theorem le_dyUp {H : ℝ≥0} (n : ℕ) {t : ℝ≥0} (ht : t ≤ H) : t ≤ dyUp H n t := by
  refine le_min ht ?_
  rw [le_div_iff₀ (by positivity)]
  have h := Nat.le_ceil ((t : ℝ) * 2 ^ n)
  exact_mod_cast h

theorem dyUp_le_add (H : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    (dyUp H n t : ℝ) ≤ t + (2 ^ n)⁻¹ := by
  have h1 : dyUp H n t ≤ (⌈(t : ℝ) * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n := min_le_right _ _
  have h1' : (dyUp H n t : ℝ) ≤ (⌈(t : ℝ) * 2 ^ n⌉₊ : ℝ) / 2 ^ n := by exact_mod_cast h1
  refine h1'.trans ?_
  rw [div_le_iff₀ (by positivity), add_mul, inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem dyUp_le (H : ℝ≥0) (n : ℕ) (t : ℝ≥0) : dyUp H n t ≤ H := min_le_left _ _

theorem dyUp_mem (H : ℝ≥0) (n : ℕ) (t : ℝ≥0) :
    dyUp H n t ∈ insert H ((fun j : ℕ ↦ (j : ℝ≥0) / 2 ^ n) '' Iic ⌈(H : ℝ) * 2 ^ n⌉₊) := by
  rcases le_total H ((⌈(t : ℝ) * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n) with h | h
  · left; exact min_eq_left h
  · right
    refine ⟨⌈(t : ℝ) * 2 ^ n⌉₊, ?_, (min_eq_right h).symm⟩
    simp only [mem_Iic]
    have h' : ((⌈(t : ℝ) * 2 ^ n⌉₊ : ℝ≥0) : ℝ) / 2 ^ n ≤ H := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity)] at h'
    have h'' : (⌈(t : ℝ) * 2 ^ n⌉₊ : ℝ) ≤ ⌈(H : ℝ) * 2 ^ n⌉₊ := by
      push_cast at h'
      exact h'.trans (Nat.le_ceil _)
    exact_mod_cast h''

/-- The values of the rounding form a finite set. -/
theorem finite_range_dyUp (H : ℝ≥0) (n : ℕ) : (range (dyUp H n)).Finite :=
  ((Finite.image _ (finite_Iic _)).insert H).subset fun _ ⟨t, ht⟩ ↦ ht ▸ dyUp_mem H n t

/-- `dyUp H n t ≤ s` is decided by `t` at the grid point below `s`. -/
theorem dyUp_le_iff {H : ℝ≥0} (n : ℕ) {t s : ℝ≥0} (hs : s < H) :
    dyUp H n t ≤ s ↔ t ≤ (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  unfold dyUp
  rw [min_le_iff, or_iff_right (not_le.mpr hs)]
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [div_le_iff₀ h2, le_div_iff₀ h2]
  constructor
  · intro h
    have h' : ⌈(t : ℝ) * 2 ^ n⌉₊ ≤ ⌊(s : ℝ) * 2 ^ n⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]
      exact h
    exact (Nat.le_ceil _).trans (by exact_mod_cast h')
  · intro h
    have h' : ⌈(t : ℝ) * 2 ^ n⌉₊ ≤ ⌊(s : ℝ) * 2 ^ n⌋₊ := Nat.ceil_le.mpr h
    exact (by exact_mod_cast h' : (⌈(t : ℝ) * 2 ^ n⌉₊ : ℝ) ≤ ⌊(s : ℝ) * 2 ^ n⌋₊).trans
      (Nat.floor_le (by positivity))

theorem floorGrid_le (n : ℕ) (s : ℝ≥0) : (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n ≤ s := by
  rw [div_le_iff₀ (by positivity), ← NNReal.coe_le_coe]
  push_cast
  exact Nat.floor_le (by positivity)

/-- **A random schedule rounded up to the dyadic grid.** -/
def RSched.round {H : ℝ≥0} (S : RSched ℱ H k N) (n : ℕ) : RSched ℱ H k N where
  time j ω := dyUp H n (S.time j ω)
  time_le j ω := dyUp_le H n _
  label := S.label
  stopping j := by
    intro s
    by_cases hs : s < H
    · have he : {ω | ((dyUp H n (S.time j ω) : ℝ≥0) : WithTop ℝ≥0) ≤ s} =
          {ω | (S.time j ω : WithTop ℝ≥0) ≤ ((⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n : ℝ≥0)} := by
        ext ω
        simp only [mem_ofPred_eq, WithTop.coe_le_coe]
        exact dyUp_le_iff n hs
      rw [he]
      exact ℱ.mono (floorGrid_le n s) _ (S.stopping j _)
    · have he : {ω | ((dyUp H n (S.time j ω) : ℝ≥0) : WithTop ℝ≥0) ≤ s} = univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true, WithTop.coe_le_coe]
        exact (dyUp_le H n _).trans (not_lt.mp hs)
      rw [he]
      exact MeasurableSet.univ
  known j i s := by
    by_cases hs : s < H
    · have he : {ω | S.label ω j = i} ∩ {ω | dyUp H n (S.time j ω) ≤ s} =
          {ω | S.label ω j = i} ∩ {ω | S.time j ω ≤ (⌊(s : ℝ) * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq, dyUp_le_iff n hs]
      rw [he]
      exact ℱ.mono (floorGrid_le n s) _ (S.known j i _)
    · have he : {ω | S.label ω j = i} ∩ {ω | dyUp H n (S.time j ω) ≤ s} =
          {ω | S.label ω j = i} ∩ {ω | S.time j ω ≤ H} := by
        ext ω
        simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · exact fun h ↦ ⟨h.1, S.time_le j ω⟩
        · exact fun h ↦ ⟨h.1, (dyUp_le H n _).trans (not_lt.mp hs)⟩
      rw [he]
      exact ℱ.mono (not_lt.mp hs) _ (S.known j i H)

theorem RSched.round_time {H : ℝ≥0} (S : RSched ℱ H k N) (n : ℕ) (j : Fin k) (ω : Ω) :
    (S.round n).time j ω = dyUp H n (S.time j ω) := rfl

theorem RSched.round_label {H : ℝ≥0} (S : RSched ℱ H k N) (n : ℕ) :
    (S.round n).label = S.label := rfl

end
end MindFormal.A1067NativeFlowKernel
