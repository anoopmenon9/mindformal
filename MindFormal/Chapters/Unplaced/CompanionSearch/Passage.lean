/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionSearch.PassageCertificate

/-! Exact positive-noise dormant-content passage scale. -/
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

/-- 11.7.1, ORDER L869. At positive constant norm of the original finite
activity loading, normalize its actual innovation and retain the native
scalar dynamics on every horizon. On this source the constructed reflected
held-target comparison has the entire-series R6 Laplace transform and R7
finite mean, including the zero target. The live nonnegative full target
has finite positive actual mean bounded by the zero-target comparison,
and its inverse mean is bounded below by the strictly positive zero-target
scale. A complete target zero until the actual first hit gives the exact
R7 double integral. II/III/D4, both clocks and causal inputs remain live;
no selected-event conditioning, recruitment, reset or hazard is supplied. -/
@[clause "11.7" 1]
theorem result_11_7_1 (a : A) (i : Fin (N a)) {χ : ℝ} (hχ : 0 < χ)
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
          Real.exp ((E.observed.member a).activity.ν / χ ^ 2 * (y ^ 2 - z ^ 2))) :=
  native_passage_certificate E a i hχ hn hlo hup α x hx hxα h0

end
end MindFormal.CompanionSearch
