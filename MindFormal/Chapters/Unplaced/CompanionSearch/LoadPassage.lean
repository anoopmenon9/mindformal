/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.CompanionSearch.LoadPassage

/-! Fixed-support competing load and its zero-target floor. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory A699Shared
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E F : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 11.7.2, ORDER L869. At fixed own support, full base pool, entry,
rate and original loading norm, ordered additional load gives exactly R7's
extra native mean waiting price. It is nonnegative, and strictly positive
exactly when load increases and the former clipped target is positive.
Normalize the first condition's original innovation while retaining all
its native dynamics; on it every positive-deadline held comparison orders
the full first-hit events, probabilities, means and inverse means, with
the same exact strictness condition. Complete targets are held until the
native hits only where their actual mean is identified. Both writers,
traces, causal world and clocks remain live; no hazard order is asserted. -/
@[clause "11.7" 2]
theorem result_11_7_2 (a : A) (i : Fin (N a))
    {χ x α z P g D₁ D₂ : ℝ} (hχ : 0 < χ) (hx : 0 ≤ x) (ha : x < α)
    (hz : 0 ≤ z) (hP : 0 < P) (hg : 0 ≤ g) (hD : 0 ≤ D₁) (hDD : D₁ ≤ D₂)
    (hrate : (F.observed.member a).activity.ν = (E.observed.member a).activity.ν)
    (hnE : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hnF : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((F.observed.member a).amplitude
      (F.observed.path a t ω, F.observed.input t ω a, F.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hloE : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hupE : (E.normal.range a).upper (.inr (.inl i)) = none)
    (hloF : (F.normal.range a).lower (.inr (.inl i)) = some 0)
    (hupF : (F.normal.range a).upper (.inr (.inl i)) = none)
    (h0E : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x)
    (h0F : ∀ᵐ ω ∂μ, activity F.observed a 0 ω i = x)
    (hTE : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity E.observed a s ω i) α ω →
      target E.observed a t ω i = loadTarget z P g D₁)
    (hTF : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity F.observed a s ω i) α ω →
      target F.observed a t ω i = loadTarget z P g D₂) :
    let ν := (E.observed.member a).activity.ν
    let τE : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity E.observed a t ω i) α
    let τF : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity F.observed a t ω i) α
    ((∫ ω, (τF ω).toReal ∂μ) - (∫ ω, (τE ω).toReal ∂μ) =
      ouMeanPotential ν χ (loadTarget z P g D₂) α x -
        ouMeanPotential ν χ (loadTarget z P g D₁) α x) ∧
    0 ≤ (∫ ω, (τF ω).toReal ∂μ) - (∫ ω, (τE ω).toReal ∂μ) ∧
    (0 < (∫ ω, (τF ω).toReal ∂μ) - (∫ ω, (τE ω).toReal ∂μ) ↔
      D₁ < D₂ ∧ 0 < loadTarget z P g D₁) ∧
    (∃ (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W μ)
      (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t ↦ W t ω),
      (∀ ω, W 0 ω = 0) ∧
      (∀ᵐ ω ∂μ, ∀ H : ℝ≥0,
        ScalarDynamics H.coe_nonneg
          (restrictScalar H (fun t ↦ activity E.observed a t ω i)
            (activity_continuous E.observed a ω i))
          (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
          (fun t ↦ ν *
            (target E.observed a t.toNNReal ω i - activity E.observed a t.toNNReal ω i))) ∧
      ∀ H : ℝ≥0, 0 < H → FixedSupportOrder
        (BrownianFiltration.singleton_natural hW hm)
        ⟨ν, (E.observed.member a).activity.ν_pos.le⟩
        χ H x α z P g D₁ D₂) :=
  native_load_waiting_price E F a i hχ hx ha hz hP hg hD hDD hrate hnE hnF
    hloE hupE hloF hupF h0E h0F hTE hTF

/-- 11.7.3, ORDER L869. With positive inhibition and fixed support,
base pool and noise, load beyond z/g-P clips the full held comparison
target to zero. The actual native zero-until-hit mean is exactly R7's
finite positive zero-target mean, with strictly positive inverse scale;
all larger loads keep that same target and mean. With zero own support
this plateau holds for every nonnegative load. The accompanying native
mean certificate retains the zero-target inverse-mean floor for a general
nonnegative full native target. No suppression below zero, reset, or
recruitment from a raw crossing is inferred. -/
@[clause "11.7" 3]
theorem result_11_7_3 (a : A) (i : Fin (N a)) {χ x α z P g D : ℝ}
    (hχ : 0 < χ) (hx : 0 ≤ x) (ha : x < α)
    (hP : 0 < P) (hg : 0 < g) (hD : 0 ≤ D) (hfloor : z / g - P ≤ D)
    (hn : ∀ᵐ ω ∂μ, ∀ t, (∑' j, ((E.observed.member a).amplitude
      (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a)
        (.inr (.inl i)) j) ^ 2) = χ ^ 2)
    (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none)
    (h0 : ∀ᵐ ω ∂μ, activity E.observed a 0 ω i = x)
    (hT : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) <
      levelHit (fun s ω ↦ activity E.observed a s ω i) α ω →
      target E.observed a t ω i = loadTarget z P g D) :
    let ν := (E.observed.member a).activity.ν
    let τ : Ω → ℝ≥0∞ := levelHit (fun t ω ↦ activity E.observed a t ω i) α
    NativeMeanScale E a i χ α x ∧ loadTarget z P g D = 0 ∧
    (∫ ω, (τ ω).toReal ∂μ) = ouMeanPotential ν χ 0 α x ∧
    0 < (∫ ω, (τ ω).toReal ∂μ)⁻¹ ∧
    (∀ D' : ℝ, D ≤ D' → loadTarget z P g D' = 0 ∧
      ouMeanPotential ν χ (loadTarget z P g D') α x = ouMeanPotential ν χ 0 α x) ∧
    (z = 0 → ∀ D' : ℝ, 0 ≤ D' → loadTarget z P g D' = 0) :=
  native_load_floor E a i hχ hx ha hP hg hD hfloor hn hlo hup h0 hT

end
end MindFormal.CompanionSearch
