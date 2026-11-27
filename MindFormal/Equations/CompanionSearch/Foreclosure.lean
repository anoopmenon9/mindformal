/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Equations.Basic
import MindFormal.Tools.ActivityConvolution
import MindFormal.Tools.CompanionAttention.Latency
import Mathlib.Tactic

/-! Exact held-support first roots, and foreclosure under arbitrary switching below the ceiling. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory CompanionAttention

theorem constant_convolution {ν : ℝ} (hν : 0 < ν) (z T t : ℝ) :
    expConv ν z (fun _ ↦ T) t = referenceActivity ν T z t := by
  rw [expConv_eq, intervalIntegral.integral_mul_const, ← mul_assoc, expKernel_integral hν]
  unfold referenceActivity
  ring

theorem below_held_ceiling {ν T z α t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (hz : z < α) (hT : T ≤ α) : referenceActivity ν T z t < α := by
  have he := Real.exp_pos (-ν * t)
  have he1 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hp := mul_pos (sub_pos.mpr hz) he
  have hq := mul_nonneg (sub_nonneg.mpr hT) (sub_nonneg.mpr he1)
  unfold referenceActivity
  nlinarith

/-- R4 includes equality at the first root, every earlier time, and the
strictly positive finite latency for a start below the bar. -/
theorem held_first_root {ν T z α : ℝ} (hν : 0 < ν) (hz : z < α) (hT : α < T) :
    let τ := referenceLatency ν T z α
    0 < τ ∧ referenceActivity ν T z τ = α ∧
      ∀ t : ℝ, α ≤ referenceActivity ν T z t ↔ τ ≤ t := by
  intro τ
  have hden : 0 < T - α := sub_pos.mpr hT
  have hnum : 0 < T - z := by linarith
  have hratio : 1 < (T - z) / (T - α) := (one_lt_div hden).mpr (by linarith)
  have hτ : 0 < τ := div_pos (Real.log_pos hratio) hν
  have hexp : Real.exp (-ν * τ) = (T - α) / (T - z) := by
    have he : -ν * τ = -Real.log ((T - z) / (T - α)) := by
      dsimp [τ, referenceLatency]
      field_simp
    rw [he, Real.exp_neg, Real.exp_log (div_pos hnum hden), inv_div]
  have hroot : referenceActivity ν T z τ = α := by
    unfold referenceActivity
    rw [hexp]
    field_simp
    ring
  refine ⟨hτ, hroot, ?_⟩
  intro t
  have hactivity : α ≤ referenceActivity ν T z t ↔
      Real.exp (-ν * t) ≤ (T - α) / (T - z) := by
    rw [le_div_iff₀ hnum]
    unfold referenceActivity
    constructor <;> intro h <;> nlinarith
  rw [hactivity, ← hexp, Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith

/-- For a bounded family of holdable complete target levels, arbitrary
effort is foreclosed exactly at its supremum. Switching below that ceiling
cannot create a transient hit: its full positive exponential convolution
stays strictly below the bar. Equality at the ceiling is asymptotic.
Conversely an offered level above the bar has R4's finite first root.
This is the declared noise-free support comparison, not a noisy mind. -/
theorem holdable_foreclosure {ν z α : ℝ} (hν : 0 < ν) (hz0 : 0 ≤ z) (hz : z < α)
    (levels : Set ℝ) (hb : BddAbove levels) :
    ((∀ T ∈ levels, ∀ t : ℝ, 0 ≤ t → referenceActivity ν T z t < α) ↔
      sSup (insert 0 levels) ≤ α) ∧
    (sSup (insert 0 levels) ≤ α → ∀ (target : ℝ → ℝ) (t : ℝ), 0 ≤ t →
      IntervalIntegrable target volume 0 t →
      (∀ s ∈ Icc 0 t, target s ∈ levels) → expConv ν z target t < α) ∧
    (α < sSup (insert 0 levels) → ∃ T ∈ levels,
      0 < referenceLatency ν T z α ∧
      referenceActivity ν T z (referenceLatency ν T z α) = α ∧
      ∀ t : ℝ, α ≤ referenceActivity ν T z t ↔ referenceLatency ν T z α ≤ t) := by
  have hb' : BddAbove (insert (0 : ℝ) levels) := hb.insert 0
  have hn' : (insert (0 : ℝ) levels).Nonempty := ⟨0, by simp⟩
  have hall : (∀ T ∈ levels, T ≤ α) ↔ sSup (insert 0 levels) ≤ α := by
    rw [csSup_le_iff hb' hn']
    constructor
    · intro h T ht
      rcases ht with ht | ht
      · subst T
        exact hz0.trans hz.le
      · exact h T ht
    · intro h T ht
      exact h T (mem_insert_of_mem 0 ht)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hall]
    constructor
    · intro h T hT
      by_contra! ht
      have hr := held_first_root hν hz ht
      exact (h T hT _ hr.1.le).ne hr.2.1
    · intro h T hT t ht
      exact below_held_ceiling hν ht hz (h T hT)
  · intro h target t ht hint hlevel
    have hm := expConv_mono hν ht (x₀ := z) (x₀' := z) le_rfl hint
      intervalIntegrable_const
      (fun s hs ↦ (le_csSup hb' (mem_insert_of_mem 0 (hlevel s hs))).trans h)
    rw [constant_convolution hν] at hm
    exact hm.trans_lt (below_held_ceiling hν ht hz le_rfl)
  · intro h
    obtain ⟨T, hT, ha⟩ := (lt_csSup_iff hb' hn').mp h
    rcases hT with hT | hT
    · subst T
      linarith
    · exact ⟨T, hT, held_first_root hν hz ha⟩

end
end MindFormal.CompanionSearch
