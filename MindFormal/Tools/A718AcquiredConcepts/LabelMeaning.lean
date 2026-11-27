/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A699Shared.ConditionalScores

/-! Missing-label mass and pairing at the complete history before averaging. -/

namespace MindFormal.A718AcquiredConcepts
noncomputable section
open Set MeasureTheory A699Shared
open scoped BigOperators

theorem missing_mass {L : Type*} [Fintype L] {p : Option L → ℝ}
    (hp : IsLabelMass p) : p none = 1 - ∑ i, p (some i) := by
  have hs := hp.2
  rw [Fintype.sum_option] at hs
  linarith

theorem paired_native_formulas {Ω L : Type*} [m₀ : MeasurableSpace Ω] [Fintype L]
    [MeasurableSpace (Option L)] [MeasurableSingletonClass (Option L)]
    (μ : Measure Ω) (past : Set.Iic m₀) (A : Set Ω) (f g : Ω → Option L) :
    conditionalD μ past.1 A f g =
      (∫ ω in A, (1 - ∑ i : Option L,
        conditionalLabels μ past.1 f ω i * conditionalLabels μ past.1 g ω i) ∂μ) / μ.real A ∧
    conditionalX μ past.1 A f g =
      (∫ ω in A, ((∑ i : Option L,
        (conditionalLabels μ past.1 f ω i - conditionalLabels μ past.1 g ω i) ^ 2) / 2) ∂μ) /
          μ.real A := ⟨rfl, rfl⟩

/-- For a tolerance at least the aperture, two finite records match in
time exactly when their labels match. The statement keeps the tolerance hold. -/
theorem aperture_matching {L : Type*} (H tolerance s t : ℝ)
    (htol : H ≤ tolerance) (hs : s ∈ Icc 0 H) (ht : t ∈ Icc 0 H) (i j : L) :
    (i = j ∧ |s - t| ≤ tolerance) ↔ i = j := by
  have hdist : |s - t| ≤ tolerance := abs_le.mpr ⟨by linarith [hs.1, ht.2],
    by linarith [hs.2, ht.1]⟩
  simp only [hdist, and_true]

end
end MindFormal.A718AcquiredConcepts
