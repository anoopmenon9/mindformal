/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.PreparedRead

/-! Zero preparation duration uses the direct initial error, without the
reflection/Gronwall enlargement used for a positive preparation interval. -/
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J] [DecidableEq J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {δ : ℝ}
  {star : MindState (Fin (N a)) (n a) (V a) (Λ a)}

namespace ProbeControls
variable (C : ProbeControls E a H star δ)
  (hinit : ∀ ω, ‖memoryState E a 0 ω - star ∘ memoryIndex‖ ≤ δ)

def directData : ProbeData E a H :=
  C.ofEntry univ MeasurableSet.univ 0 (by simp)
    (fun ω _ ↦ hinit ω)

theorem direct_probability (i : Fin (N a)) (j₀ : J) {χ α b : ℝ}
    (hα : 0 < α) (hχ : Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ)
    (hc : NativeCalibration E a i χ α j₀) (hH : 0 < H)
    (hψ : ∀ z, (E.observed.member a).transform.ψ z = max z 0)
    (hb : 0 ≤ b) (hbpos : 0 < (C.directData hinit).δT → 0 < b) :
    let D := C.directData hinit
    let ν := (E.observed.member a).activity.ν
    ReadBand (nativeRecall E a 0 H i α) (historyPassage ν χ α (D.refTarget i) (D.xstar i) H)
      H (calibratedLength ν χ (D.refTarget i) α)
      (calibratedTransform ν χ (D.refTarget i) (min (D.xstar i) α))
      (calibratedDistanceAllowance ν χ α δ D.δT H b)
      (min 1 (D.εenv + calibratedFailureAllowance ν χ α D.δT H b)) := by
  obtain ⟨hl, hu⟩ := (C.directData hinit).probability_bracket i j₀ hα hχ hc hH hψ hb hbpos
  have hδ : (C.directData hinit).δ₀ = δ := rfl
  rw [hδ] at hl hu
  have href := history_reference_probability (hB.brownian j₀)
    (E.observed.member a).activity.ν_pos hα.le hχ
    ((C.directData hinit).refTarget_nonneg i) ((C.directData hinit).xstar_nonneg i) H
  apply readBand_of_endpoints ⟨measureReal_nonneg, measureReal_le_one⟩ _
    (by simpa only [nativeRecall, zero_add] using hl)
    (by simpa only [nativeRecall, zero_add] using hu)
  rw [← href]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

end ProbeControls

structure EndpointBranches
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) : Prop where
  zero : ∀ a s H i, nativeRecall E a s H i 0 = 1
  deadline : ∀ a s i α, nativeRecall E a s 0 i α =
    μ.real {ω | α ≤ activity E.observed a s ω i}
  aware : ∀ a s H i α, (∀ᵐ ω ∂μ, α ≤ activity E.observed a s ω i) →
    nativeRecall E a s H i α = 1
  direct : ∀ (a : A) (H : ℝ≥0)
    (star : MindState (Fin (N a)) (n a) (V a) (Λ a)) (δ : ℝ)
    (C : ProbeControls E a H star δ)
    (hinit : ∀ ω, ‖memoryState E a 0 ω - star ∘ memoryIndex‖ ≤ δ)
    (i : Fin (N a)) (j₀ : J) (χ α b : ℝ),
    0 < α → Real.sqrt (2 * (E.observed.member a).activity.ν) * α < χ →
    NativeCalibration E a i χ α j₀ → 0 < H →
    (∀ z, (E.observed.member a).transform.ψ z = max z 0) →
    0 ≤ b → (0 < (C.directData hinit).δT → 0 < b) →
    let D := C.directData hinit
    let ν := (E.observed.member a).activity.ν
    ReadBand (nativeRecall E a 0 H i α) (historyPassage ν χ α (D.refTarget i) (D.xstar i) H)
      H (calibratedLength ν χ (D.refTarget i) α)
      (calibratedTransform ν χ (D.refTarget i) (min (D.xstar i) α))
      (calibratedDistanceAllowance ν χ α δ D.δT H b)
      (min 1 (D.εenv + calibratedFailureAllowance ν χ α D.δT H b))

theorem endpoint_branches
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    EndpointBranches E :=
  ⟨nativeRecall_zero E, nativeRecall_deadline_zero E,
    fun a s H i _ h ↦ nativeRecall_aware E a s H i h,
    fun _ _ _ _ C hinit i j₀ _ _ _ hα hχ hc hH hψ hb hbp ↦
      C.direct_probability hinit i j₀ hα hχ hc hH hψ hb hbp⟩

end
end MindFormal.A716RecallConsumers
