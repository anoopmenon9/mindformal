/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! An arbitrary measurable set of examination intervals and the complete
systematic change on its complement. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory

theorem episode_integral_lower {f : ℝ → ℝ} {S : Set ℝ} {H δ B : ℝ}
    (hH : 0 ≤ H) (hS : MeasurableSet S) (hf : IntervalIntegrable f volume 0 H)
    (inside : ∀ u ∈ Icc 0 H, u ∈ S → δ ≤ f u)
    (outside : -B ≤ ∫ u in 0..H, Sᶜ.indicator f u) :
    δ * (∫ u in 0..H, S.indicator (fun _ ↦ (1 : ℝ)) u) - B ≤
      ∫ u in 0..H, f u := by
  have hfi : IntervalIntegrable (S.indicator f) volume 0 H :=
    ⟨hf.1.indicator hS, hf.2.indicator hS⟩
  have hfc : IntervalIntegrable (Sᶜ.indicator f) volume 0 H :=
    ⟨hf.1.indicator hS.compl, hf.2.indicator hS.compl⟩
  have hci : IntervalIntegrable (S.indicator (fun _ ↦ δ)) volume 0 H :=
    ⟨intervalIntegrable_const.1.indicator hS, intervalIntegrable_const.2.indicator hS⟩
  have hm := intervalIntegral.integral_mono_on hH hci hfi (fun u hu ↦ by
    by_cases hs : u ∈ S
    · simpa only [indicator_of_mem hs] using inside u hu hs
    · simp only [indicator_of_notMem hs, le_refl])
  have hconst : S.indicator (fun _ ↦ δ) =
      fun u ↦ δ * S.indicator (fun _ ↦ (1 : ℝ)) u := by
    funext u
    by_cases hs : u ∈ S <;> simp [hs]
  rw [hconst, intervalIntegral.integral_const_mul] at hm
  have hadd : (∫ u in 0..H, S.indicator f u) +
      (∫ u in 0..H, Sᶜ.indicator f u) = ∫ u in 0..H, f u := by
    rw [← intervalIntegral.integral_add hfi hfc]
    congr 1
    funext u
    by_cases hs : u ∈ S <;> simp [hs]
  linarith

end
end MindFormal.CompanionAttention
