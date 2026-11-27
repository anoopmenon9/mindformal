/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.CompanionAttention.ActionLatency
import MindFormal.Tools.CompanionAttention.FailureTransfer

/-! Native latency statistics. The response interval is derived from the
complete process and both guards before the exceptional tails are charged. -/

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

def detectionLower (a : A) (K z e₀ dT b : ℝ) : ℝ :=
  referenceLatency (E.observed.member a).activity.ν K z
    ((E.observed.member a).reads.actionBar - (e₀ + 4 * b + dT))

def detectionUpper (a : A) (K z e₀ dT b : ℝ) : ℝ :=
  referenceLatency (E.observed.member a).activity.ν K z
    ((E.observed.member a).reads.actionBar + (e₀ + 4 * b + dT))

structure LiveDetection (a : A) (H : ℝ≥0) (i : Fin (N a)) (K z e₀ dT b : ℝ)
    (G : Set Ω) (ε : ℝ) : Prop where
  floor : (E.normal.range a).lower (.inr (.inl i)) = some 0
  uncapped : (E.normal.range a).upper (.inr (.inl i)) = none
  measurable : MeasurableSet G
  probability : 1 - ε ≤ μ.real G
  failure : ε < 1 / 2
  budget : ∀ ω ∈ G, DetectionBudget E a H ω i K z e₀ dT b

theorem native_latency_good (a : A) (H : ℝ≥0) (i : Fin (N a))
    (K z e₀ dT b ε : ℝ) (G : Set Ω) (C : LiveDetection E a H i K z e₀ dT b G ε)
    (RT : Ω → ℝ) (hRT : NativeLatencyRead E a RT) :
    ∀ᵐ ω ∂μ, ω ∈ G → RT ω ∈
      Icc (detectionLower E a K z e₀ dT b) (detectionUpper E a K z e₀ dT b) := by
  filter_upwards [native_detection_interval E a H i C.floor C.uncapped] with ω he hω
  obtain ⟨t, ht, hact⟩ := he K z e₀ dT b (C.budget ω hω)
  rw [hRT H ω t i hact]
  exact ht

theorem native_latency_nonnegative_bounds (a : A) (H : ℝ≥0) (i : Fin (N a))
    (K z e₀ dT b ε : ℝ) (G : Set Ω) (C : LiveDetection E a H i K z e₀ dT b G ε) :
    0 ≤ detectionLower E a K z e₀ dT b ∧ 0 ≤ detectionUpper E a K z e₀ dT b := by
  have hne : G.Nonempty := by
    by_contra h
    have he : G = ∅ := not_nonempty_iff_eq_empty.mp h
    have hp := C.probability
    rw [he, measureReal_empty] at hp
    linarith [C.failure]
  obtain ⟨ω, hω⟩ := hne
  have D := C.budget ω hω
  have he : 0 ≤ e₀ + 4 * b + dT := by
    linarith [D.initial_error_nonnegative, D.noise_nonnegative, D.target_error_nonnegative]
  have hν := (E.observed.member a).activity.ν_pos
  constructor
  · exact (reference_hit_pos hν D.below (by linarith [D.above])).le
  · exact (reference_hit_pos hν (by linarith [D.below]) D.above).le

theorem native_latency_mean_bounds (a : A) (H : ℝ≥0) (i : Fin (N a))
    (K z e₀ dT b ε M : ℝ) (G : Set Ω) (C : LiveDetection E a H i K z e₀ dT b G ε)
    (RT : Ω → ℝ) (hRT : NativeLatencyRead E a RT) (hf : MemLp RT 2 μ)
    (h0 : 0 ≤ᵐ[μ] RT) (hM : 0 ≤ M) (hsecond : (∫ ω, RT ω ^ 2 ∂μ) ≤ M ^ 2) :
    detectionLower E a K z e₀ dT b * (1 - ε) ≤ ∫ ω, RT ω ∂μ ∧
      (∫ ω, RT ω ∂μ) ≤ detectionUpper E a K z e₀ dT b + M * Real.sqrt ε := by
  obtain ⟨hl, hu⟩ := native_latency_nonnegative_bounds E a H i K z e₀ dT b ε G C
  exact good_interval_mean C.measurable hf h0 hl hu hM hsecond C.probability
    (native_latency_good E a H i K z e₀ dT b ε G C RT hRT)

theorem native_latency_median_bounds (a : A) (H : ℝ≥0) (i : Fin (N a))
    (K z e₀ dT b ε : ℝ) (G : Set Ω) (C : LiveDetection E a H i K z e₀ dT b G ε)
    (RT : Ω → ℝ) (hRT : NativeLatencyRead E a RT) (m : ℝ)
    (hbelow : 1 / 2 ≤ μ.real {ω | RT ω ≤ m})
    (habove : 1 / 2 ≤ μ.real {ω | m ≤ RT ω}) :
    m ∈ Icc (detectionLower E a K z e₀ dT b) (detectionUpper E a K z e₀ dT b) :=
  good_interval_median C.measurable C.failure C.probability
    (native_latency_good E a H i K z e₀ dT b ε G C RT hRT) hbelow habove

end
end MindFormal.CompanionAttention
