/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.Paired

/-! Full signed S4 estimates on two native histories. The theorem applies
to arbitrary complete histories, hence to every paired actual examination;
neither a focus pulse nor a relation trajectory is prescribed. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_gain_positive (a : A) (ω : Ω) (t : ℝ≥0) :
    0 < nativeGain E a ω t :=
  (E.admitted a).gain_positive _ (fun _ _ ↦ abs_nonneg _)

structure PairedBudget (k K : ℕ) (a : A) (H : ℝ≥0) (ω : Ω) (i j : Fin (N a))
    (γ d q₀ mplus Aplus b : ℝ) : Prop where
  window_high : H ≤ (E.equations.window k).time ω
  window_low : H ≤ (F.equations.window K).time ω
  start : relationPath E a ω i j 0 = relationPath F a ω i j 0
  gain_gap_positive : 0 < γ
  learning_positive : 0 < d
  correction_nonnegative : 0 ≤ q₀
  loss_upper_nonnegative : 0 ≤ Aplus
  forcing_positive : 0 < γ * d - mplus * q₀
  gain_gap : ∀ s ∈ Icc (0 : ℝ) H,
    γ ≤ nativeGain E a ω s.toNNReal - nativeGain F a ω s.toNNReal
  gain_upper : ∀ s ∈ Icc (0 : ℝ) H, nativeGain E a ω s.toNNReal ≤ mplus
  loss : ∀ s ∈ Icc (0 : ℝ) H,
    0 ≤ pairLoss E a ω i j s ∧ pairLoss E a ω i j s ≤ Aplus
  noise : ∀ s ∈ Icc (0 : ℝ) H, |pairNoise E F k K a ω i j s| ≤ b

theorem native_pair_positive (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ k K a (H : ℝ≥0) i j γ d q₀ mplus Aplus b,
      PairedBudget E F k K a H ω i j γ d q₀ mplus Aplus b →
      (∀ s ∈ Icc (0 : ℝ) H, d ≤ pairLowLearning F a ω i j s) →
      (∀ s ∈ Icc (0 : ℝ) H, -q₀ ≤ pairCorrection E F a ω i j s) →
      (γ * d - mplus * q₀) * relaxationTime Aplus H - 2 * b ≤
        relationPath E a ω i j H - relationPath F a ω i j H := by
  filter_upwards [native_pair_variation E F floorE floorF]
    with ω he k K a H i j γ d q₀ mplus Aplus b C hG hQ
  obtain ⟨hA, hFI, hN, hidentity⟩ :=
    he k K a H C.window_high C.window_low i j C.start
  apply gain_endpoint_lower H.coe_nonneg hA hFI hN
    C.loss_upper_nonnegative C.forcing_positive.le C.loss _ C.noise hidentity
  intro s hs
  have hm := (native_gain_positive E a ω s.toNNReal).le
  have hgap := C.gain_gap s hs
  have hprod := mul_le_mul hgap (hG s hs) C.learning_positive.le
    (show 0 ≤ nativeGain E a ω s.toNNReal - nativeGain F a ω s.toNNReal by
      linarith [C.gain_gap_positive])
  have hq := mul_le_mul_of_nonneg_left (hQ s hs) hm
  have hu := mul_le_mul_of_nonneg_right (C.gain_upper s hs) C.correction_nonnegative
  dsimp only [pairForcing]
  nlinarith

theorem native_pair_negative (floorE : A674GeneralNoise.FloorOnly E)
    (floorF : A674GeneralNoise.FloorOnly F) :
    ∀ᵐ ω ∂μ, ∀ k K a (H : ℝ≥0) i j γ d q₀ mplus Aplus b,
      PairedBudget E F k K a H ω i j γ d q₀ mplus Aplus b →
      (∀ s ∈ Icc (0 : ℝ) H, pairLowLearning F a ω i j s ≤ -d) →
      (∀ s ∈ Icc (0 : ℝ) H, pairCorrection E F a ω i j s ≤ q₀) →
      relationPath E a ω i j H - relationPath F a ω i j H ≤
        -(γ * d - mplus * q₀) * relaxationTime Aplus H + 2 * b := by
  filter_upwards [native_pair_variation E F floorE floorF]
    with ω he k K a H i j γ d q₀ mplus Aplus b C hG hQ
  obtain ⟨hA, hFI, hN, hidentity⟩ :=
    he k K a H C.window_high C.window_low i j C.start
  apply gain_endpoint_upper H.coe_nonneg hA hFI hN
    C.loss_upper_nonnegative C.forcing_positive.le C.loss _ C.noise hidentity
  intro s hs
  have hm := (native_gain_positive E a ω s.toNNReal).le
  have hgap := C.gain_gap s hs
  have hprod := mul_le_mul hgap (show d ≤ -pairLowLearning F a ω i j s by
      linarith [hG s hs]) C.learning_positive.le
    (show 0 ≤ nativeGain E a ω s.toNNReal - nativeGain F a ω s.toNNReal by
      linarith [C.gain_gap_positive])
  have hq := mul_le_mul_of_nonneg_left (hQ s hs) hm
  have hu := mul_le_mul_of_nonneg_right (C.gain_upper s hs) C.correction_nonnegative
  dsimp only [pairForcing]
  nlinarith

end
end MindFormal.CompanionAttention
