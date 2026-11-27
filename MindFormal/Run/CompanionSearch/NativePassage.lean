/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A699Shared.NativeMeanBarriers
import MindFormal.Run.A699Shared.NativeTarget
import MindFormal.Tools.CompanionSearch.PassageMean

/-! Evaluated native passage scales without conditioning on a target event. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The nonnegative full native target supplies the zero-target waiting
upper bound with no target-envelope premise. Its global bound by one also
proves a positive actual mean. The original finite-source loading direction
may adapt to the full state while its norm stays the printed constant.
Both learning equations, native clocks, causal inputs and D4 remain live.
The certificate records finiteness, positive mean and inverse-mean floor. -/
def NativeMeanScale (a : A) (i : Fin (N a)) (χ α x : ℝ) : Prop :=
    let τ : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity E.observed a t ω i) α
    let ν := (E.observed.member a).activity.ν
    (∀ᵐ ω ∂μ, τ ω < ∞) ∧ Integrable (fun ω ↦ (τ ω).toReal) μ ∧
      0 < (∫ ω, (τ ω).toReal ∂μ) ∧
      (∫ ω, (τ ω).toReal ∂μ) ≤ ouMeanPotential ν χ 0 α x ∧
      0 < (ouMeanPotential ν χ 0 α x)⁻¹ ∧
      (ouMeanPotential ν χ 0 α x)⁻¹ ≤ (∫ ω, (τ ω).toReal ∂μ)⁻¹

theorem native_passage_scale (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (α x : ℝ) (hx : 0 ≤ x) (hxα : x < α)
    (h0 : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x) :
    NativeMeanScale E a i χ α x := by
  unfold NativeMeanScale
  intro τ ν
  have ht : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity E.observed a s ω i) α ω →
      0 ≤ target E.observed a t ω i ∧ target E.observed a t ω i ≤ 1 := by
    filter_upwards [nativeBoundedTarget_original E a] with ω he t _
    rw [← he]
    exact nativeBoundedTarget_bounds E a t ω i
  have hb := native_mean_barriers E a i hχ hn hlo hup 0 1 α x hx hxα.le h0 ht
  have hm0 : 0 < ouMeanPotential ν χ 0 α x := passage_mean_positive hχ.ne' hx hxα
  have hm1 : 0 < ouMeanPotential ν χ 1 α x := passage_mean_positive hχ.ne' hx hxα
  have hm : 0 < ∫ ω, (τ ω).toReal ∂μ := hm1.trans_le hb.2.2.2.2.1
  exact ⟨hb.2.2.1, hb.2.2.2.1, hm, hb.2.2.2.2.2, inv_pos.mpr hm0,
    (inv_le_inv₀ hm0 hm).mpr hb.2.2.2.2.2⟩

/-- A constant complete target up to the actual first hit gives exactly
R7's finite double integral. This is an unconditional target hold, rather
than conditioning on histories selected for keeping the target fixed. -/
theorem native_exact_passage_mean (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (T α x : ℝ) (hx : 0 ≤ x) (hxα : x ≤ α)
    (h0 : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x)
    (hT : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity E.observed a s ω i) α ω →
      target E.observed a t ω i = T) :
    (∫ ω, ENNReal.toReal (levelHit (fun t ω ↦ activity E.observed a t ω i) α ω) ∂μ) =
      (2 / χ ^ 2) * ∫ y in x..α, ∫ z in (0 : ℝ)..y,
        Real.exp ((E.observed.member a).activity.ν / χ ^ 2 *
          (y ^ 2 - z ^ 2 - 2 * T * (y - z))) :=
  (native_constant_target_mean E a i hχ hn hlo hup T α x hx hxα h0 hT).2.trans
    (mean_double_integral _ _ _ _ _)

end
end MindFormal.CompanionSearch
