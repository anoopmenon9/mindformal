/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.Psychometric
import MindFormal.Tools.CompanionAttention.LiveQuartiles

/-! Attained quartiles of the actual report probability. The finite-run
conditions bound the full targets and original innovations, then native V
provides the report label. No desired response probability is assumed. -/

namespace MindFormal.CompanionAttention
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

def comparisonHighTarget (K k J g Δ : ℝ) : ℝ :=
  k * (J + Δ) / (K + 2 * k * J + k * Δ) - g

def comparisonLowTarget (K k J g Δ : ℝ) : ℝ :=
  k * J / (K + 2 * k * J + k * Δ) - g

def nativeHeavierProbability
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (i : Fin (N a)) (Δ : ℝ) : ℝ :=
  μ.real (heavierResponses (E Δ) a H i)

/-- One standard's common preparation and whole comparison bracket.
The family is allowed to contain additional tested increments. Its
printed code, strict positive reference targets, actual preparation act,
both report qualifications and all rival exclusions remain explicit. -/
structure JNDExperiment
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (i j : Fin (N a)) where
  K : ℝ
  k : ℝ
  standard : ℝ
  g : ℝ
  ν : ℝ
  d : ℝ
  prep : ℝ
  e₀ : ℝ
  dT : ℝ
  b : ℝ
  ε : ℝ
  c : ℝ
  ζ : ℝ
  zH : Ω → ℝ
  zL : Ω → ℝ
  Z : Ω → ℝ
  G : ℝ → Set Ω
  floor_positive : 0 < K
  code_positive : 0 < k
  standard_positive : 0 < standard
  rate_positive : 0 < ν
  duration_positive : 0 < d
  preparation_positive : 0 < prep
  initial_error_nonnegative : 0 ≤ e₀
  target_error_nonnegative : 0 ≤ dT
  noise_nonnegative : 0 ≤ b
  failure_nonnegative : 0 ≤ ε
  rate : ∀ Δ, ((E Δ).observed.member a).activity.ν = ν
  gate : ∀ Δ, ((E Δ).observed.member a).activity.g = g
  positive_starts : ∀ ω, 0 < zH ω ∧ 0 < zL ω
  common_bias : ∀ ω, zH ω - zL ω = Z ω
  uniform : UniformBias (μ := μ) Z prep
  c_definition : c = prep * Real.exp (-ν * d) / (2 * (1 - Real.exp (-ν * d)))
  error_definition : ζ = ε + (e₀ + 4 * b + dT) / (prep * Real.exp (-ν * d))
  small_error : ζ < 1 / 4
  lower_positive : 0 < c * (1 - 4 * ζ)
  bracket_order : c * (1 - 4 * ζ) ≤ c * (1 + 4 * ζ)
  physical : c * (1 + 4 * ζ) < k * standard / (K + k * standard)
  targets_positive : ∀ q ∈ Icc (-(c * (1 + 4 * ζ))) (c * (1 + 4 * ζ)),
    0 < comparisonHighTarget K k standard g (comparisonIncrement K k standard q) ∧
    0 < comparisonLowTarget K k standard g (comparisonIncrement K k standard q)
  budget : ∀ q ∈ Icc (-(c * (1 + 4 * ζ))) (c * (1 + 4 * ζ)),
    LiveComparison (E (comparisonIncrement K k standard q)) a H i j d
      (comparisonHighTarget K k standard g (comparisonIncrement K k standard q))
      (comparisonLowTarget K k standard g (comparisonIncrement K k standard q))
      zH zL e₀ dT b (G q) ε
  continuous : ContinuousOn (nativeHeavierProbability E a H i)
    (Icc (comparisonIncrement K k standard (-(c * (1 + 4 * ζ))))
      (comparisonIncrement K k standard (c * (1 + 4 * ζ))))

theorem native_attained_jnd
    (E : ℝ → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (H : ℝ≥0) (i j : Fin (N a)) (C : JNDExperiment E a H i j) :
    AttainedJND (nativeHeavierProbability E a H i) C.K C.k C.standard
      (C.c * (1 - 4 * C.ζ)) (C.c * (1 + 4 * C.ζ)) := by
  have hK := C.floor_positive
  have hk := C.code_positive
  have hJ := C.standard_positive
  have hF : 0 < 1 - Real.exp (-C.ν * C.d) := by
    have he : Real.exp (-C.ν * C.d) < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos C.rate_positive) C.duration_positive)
    linarith
  have hc : 0 < C.c := by
    rw [C.c_definition]
    exact div_pos (mul_pos C.preparation_positive (Real.exp_pos _)) (by positivity)
  have hζ : 0 ≤ C.ζ := by
    rw [C.error_definition]
    exact add_nonneg C.failure_nonnegative
      (div_nonneg (by linarith [C.initial_error_nonnegative, C.target_error_nonnegative,
        C.noise_nonnegative]) (mul_pos C.preparation_positive (Real.exp_pos _)).le)
  have hcp : C.c * (1 + 4 * C.ζ) < 1 :=
    C.physical.trans ((div_lt_one (by
      positivity : 0 < C.K + C.k * C.standard)).mpr (by linarith [C.floor_positive]))
  apply attained_comparison_jnd C.floor_positive C.code_positive C.standard_positive
    hc hζ C.small_error hcp C.continuous
  intro q hq
  let Δ := comparisonIncrement C.K C.k C.standard q
  have hq1 : q < 1 := hq.2.trans_lt hcp
  have htarget : comparisonHighTarget C.K C.k C.standard C.g Δ -
      comparisonLowTarget C.K C.k C.standard C.g Δ = q := by
    calc
      _ = comparisonShare C.K C.k C.standard Δ := by
        dsimp [comparisonHighTarget, comparisonLowTarget, comparisonShare]
        ring
      _ = q := comparison_inverse C.code_positive.ne' hq1.ne
        (ne_of_gt (by positivity))
  have hb := native_psychometric_bound (E Δ) a H i j C.d
    (comparisonHighTarget C.K C.k C.standard C.g Δ)
    (comparisonLowTarget C.K C.k C.standard C.g Δ) q C.zH C.zL C.Z
    C.e₀ C.dT C.b C.ε C.prep (C.G q) (C.budget q hq)
    C.preparation_positive C.uniform C.common_bias htarget
  rw [C.rate Δ] at hb
  have hscale : (1 - Real.exp (-C.ν * C.d)) * q /
      (2 * C.prep * Real.exp (-C.ν * C.d)) = q / (4 * C.c) := by
    rw [C.c_definition]
    field_simp [hF.ne', C.preparation_positive.ne', (Real.exp_pos _).ne']
    ring
  rw [hscale] at hb
  simpa only [nativeHeavierProbability, C.error_definition] using hb

end
end MindFormal.CompanionAttention
