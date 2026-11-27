/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionSearch.NativePassage

/-! The exact constant-target scale and the live native zero-target floor share an innovation. -/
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

/-- Normalize the actual original activity innovation, retaining its
complete native dynamics on every horizon. The same constructed Brownian
source supplies the entire-series R6 transform and R7 double-integral mean
for every held target, including zero. The native target need not be held:
its nonnegativity proves the finite positive mean and zero-target upper
waiting price. If it is zero until its actual first hit, R7 is exact.
The scale is an inverse mean; no reset, hazard or recruitment is asserted. -/
theorem native_passage_certificate (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (α x : ℝ) (hx : 0 ≤ x) (hxα : x < α)
    (h0 : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x) :
    NativeMeanScale E a i χ α x ∧
    (∃ (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
      (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t ↦ W t ω),
      (∀ ω, W 0 ω = 0) ∧
      (∀ᵐ ω ∂μ, ∀ H : ℝ≥0,
        ScalarDynamics H.coe_nonneg
          (restrictScalar H (fun t ↦ activity E.observed a t ω i)
            (activity_continuous E.observed a ω i))
          (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
          (fun t ↦ (E.observed.member a).activity.ν *
            (target E.observed a t.toNNReal ω i - activity E.observed a t.toNNReal ω i))) ∧
      (∀ T : ℝ, ScalarPassageLaw (BrownianFiltration.singleton_natural hW hm) hc
        ⟨(E.observed.member a).activity.ν, (E.observed.member a).activity.ν_pos.le⟩
        T χ α x)) ∧
    ((∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
        levelHit (fun s ω ↦ activity E.observed a s ω i) α ω →
        target E.observed a t ω i = 0) →
      (∫ ω, ENNReal.toReal (levelHit (fun t ω ↦ activity E.observed a t ω i) α ω) ∂μ) =
        (2 / χ ^ 2) * ∫ y in x..α, ∫ z in (0 : ℝ)..y,
          Real.exp ((E.observed.member a).activity.ν / χ ^ 2 * (y ^ 2 - z ^ 2))) := by
  refine ⟨native_passage_scale E a i hχ hn hlo hup α x hx hxα h0, ?_, ?_⟩
  · obtain ⟨W, hW, hm, hc, hzero, hd⟩ :=
      exists_native_norm_activity E a i hχ hn hlo hup
    refine ⟨W, hW, hm, hc, hzero, hd, ?_⟩
    intro T
    exact scalar_passage_scale (BrownianFiltration.singleton_natural hW hm) hc _
      T χ α x hχ hx hxα
  · intro hT
    simpa only [mul_zero, zero_mul, sub_zero] using
      native_exact_passage_mean E a i hχ hn hlo hup 0 α x hx hxα.le h0 hT

end
end MindFormal.CompanionSearch
