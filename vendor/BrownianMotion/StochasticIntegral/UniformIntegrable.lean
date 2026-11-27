/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
-- Modified for MindFormal's pins (Lean v4.35.0-rc3, Mathlib c55e6e7); NOTICE lists the edits.
module
public import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! The completed algebra/domination slice of the upstream uniform-integrability file.
ORDER L452: retain only declarations needed by the quasimartingale modification cone.
No unfinished upstream declaration is imported. -/
public section
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

lemma UniformIntegrable.add [NormedAddCommGroup E] {X Y : ι → Ω → E} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hX : UniformIntegrable X p μ) (hY : UniformIntegrable Y p μ) :
    UniformIntegrable (X + Y) p μ := by
  obtain ⟨hX₁, C_X, hC_X⟩ := hX
  obtain ⟨hY₁, C_Y, hC_Y⟩ := hY
  exact ⟨hX₁.add hY₁ hp, C_X + C_Y,
    fun i ↦ (eLpNorm_add_le hp).trans (add_le_add (hC_X i) (hC_Y i))⟩

lemma UniformIntegrable.neg [NormedAddCommGroup E] {X : ι → Ω → E} {p : ℝ≥0∞}
    (hX : UniformIntegrable X p μ) :
    UniformIntegrable (-X) p μ := by
  obtain ⟨hX₁, C, hC⟩ := hX
  exact ⟨hX₁.neg, C, by simp [hC]⟩

lemma UniformIntegrable.sub [NormedAddCommGroup E] {X Y : ι → Ω → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hX : UniformIntegrable X p μ) (hY : UniformIntegrable Y p μ) :
    UniformIntegrable (X - Y) p μ := by
  simpa [sub_eq_add_neg] using hX.add hp hY.neg

lemma uniformIntegrable_of_dominated [NormedAddCommGroup E] [NormedAddCommGroup F]
    {X : ι → Ω → E} {Y : κ → Ω → F} {p : ℝ≥0∞}
    (hY : UniformIntegrable Y p μ) (mX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hX : ∀ i, ∃ j, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ ‖Y j ω‖) :
    UniformIntegrable X p μ := by
  choose j hj using hX
  obtain ⟨hY₁, C, hC⟩ := hY
  refine ⟨unifIntegrable_iff.2 fun ε hε ↦ ?_,
    C, fun i ↦ (eLpNorm_mono_ae (mX i) (hj i)).trans (hC (j i))⟩
  obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.1 hY₁ ε hε
  exact ⟨δ, hδ, fun i s hs ↦
    (eLpNorm_mono_ae (mX i).restrict (ae_restrict_of_ae (hj i))).trans (h (j i) s hs)⟩

lemma UniformIntegrable.norm [NormedAddCommGroup E] {X : ι → Ω → E} {p : ℝ≥0∞}
    (hY : UniformIntegrable X p μ) :
    UniformIntegrable (fun t ω ↦ ‖X t ω‖) p μ := by
  refine uniformIntegrable_of_dominated hY ?_ (fun i ↦ ⟨i, by simp⟩)
  exact fun i ↦ (UniformIntegrable.aestronglyMeasurable hY i).norm


end MeasureTheory
