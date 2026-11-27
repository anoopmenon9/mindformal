/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A641Awareness.Activity

/-! Uniform constant-target enclosures extracted from the actual native
scalar equation. The innovation may have a changing original loading row. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem native_activity_enclosure (a : A) (i : Fin (N a)) (H : ℝ≥0)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ Klo Khi b : ℝ, 0 ≤ Klo → 0 ≤ Khi → 0 ≤ b →
      ∀ t : HorizonTime (H : ℝ),
      (∀ s : HorizonTime (H : ℝ), s ≤ t →
        Klo ≤ GivenCompleteHistory.target E.observed a ⟨s, s.property.1⟩ ω i ∧
        GivenCompleteHistory.target E.observed a ⟨s, s.property.1⟩ ω i ≤ Khi) →
      (∀ s : HorizonTime (H : ℝ), s ≤ t →
        |CountableScopeRepair.CompleteProjection.coordinateInnovation E a
          (.inr (.inl i)) ⟨s, s.property.1⟩ ω| ≤ b) →
      referenceActivity (E.observed.member a).activity.ν Klo
          (mindActivity (E.observed.path a 0 ω) i) t - 4 * b ≤
        mindActivity (E.observed.path a ⟨t, t.property.1⟩ ω) i ∧
      mindActivity (E.observed.path a ⟨t, t.property.1⟩ ω) i ≤
        referenceActivity (E.observed.member a).activity.ν Khi
          (mindActivity (E.observed.path a 0 ω) i) t + 4 * b := by
  filter_upwards [A641Awareness.native_activity E a H i hlo hup]
    with ω hn Klo Khi b hL hU hb t hT hw
  obtain ⟨x, w, f, hx, hw', hf, hd, hw0⟩ := hn
  obtain ⟨lo, heL, hdL⟩ := A641Awareness.reference_dynamics H.coe_nonneg
    (E.observed.member a).activity.ν_pos (hd.nonnegative _) (fun _ ↦ Klo)
    intervalIntegrable_const (fun _ _ ↦ hL)
  obtain ⟨hi, heU, hdU⟩ := A641Awareness.reference_dynamics H.coe_nonneg
    (E.observed.member a).activity.ν_pos (hd.nonnegative _) (fun _ ↦ Khi)
    intervalIntegrable_const (fun _ _ ↦ hU)
  have hbnd := A641Awareness.ordered_scalar_enclosure H.coe_nonneg
    (E.observed.member a).activity.ν_pos.le x lo hi w f _ _
    (fun s ↦ GivenCompleteHistory.target E.observed a s.toNNReal ω i)
    (fun _ ↦ Klo) (fun _ ↦ Khi) hd hdL hdU
    (by
      intro s
      have hs : (s : ℝ).toNNReal = (⟨s, s.property.1⟩ : ℝ≥0) := by
        ext
        exact Real.coe_toNNReal _ s.property.1
      simpa only [hs] using hf s)
    (by intro s; rw [heL]) (by intro s; rw [heU])
    (by simp only [heL, heU, expConv_zero]; exact ⟨le_rfl, le_rfl⟩) hb t
    (by
      intro s hs
      have ht' : (s : ℝ).toNNReal = (⟨s, s.property.1⟩ : ℝ≥0) := by
        ext
        exact Real.coe_toNNReal _ s.property.1
      simpa only [ht'] using hT s hs)
    (by intro s hs; rw [hw0, sub_zero, hw']; exact hw s hs)
  have hconst (K : ℝ) : expConv (E.observed.member a).activity.ν
      (x ⟨0, le_rfl, H.coe_nonneg⟩) (fun _ ↦ K) t =
      referenceActivity (E.observed.member a).activity.ν K
        (mindActivity (E.observed.path a 0 ω) i) t := by
    rw [expConv_eq, intervalIntegral.integral_mul_const, ← mul_assoc,
      expKernel_integral (E.observed.member a).activity.ν_pos, hx]
    change _ * mindActivity (E.observed.path a 0 ω) i + _ = _
    dsimp [referenceActivity]
    ring
  rw [heL, heU, hconst Klo, hconst Khi, hx] at hbnd
  constructor <;> linarith [hbnd.1, hbnd.2]

end
end MindFormal.CompanionAttention
