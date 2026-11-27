/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A709HeldConcepts.FullPassage

/-! Native arrival envelopes retain the random entering activity. -/
namespace MindFormal.CompanionSearch
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open A699Shared A709HeldConcepts
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Complete pre-arrival target bounds and their one failure bill. Unlike
a held scalar comparison, this full-learning comparison starts at each
run's actual random entering activity; no fixed preparation or successful
arrival is supplied. The copied driver is the original adapted innovation. -/
structure ArrivalEnvelope
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (a : A) (i : Fin (N a)) (H : ℝ≥0) (α : ℝ) where
  floor : (E.normal.range a).lower (.inr (.inl i)) = some 0
  upper_wall : (E.normal.range a).upper (.inr (.inl i)) = none
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  lower_integrable : IntervalIntegrable lo volume 0 H
  upper_integrable : IntervalIntegrable hi volume 0 H
  good : Set Ω
  enclosure : NativeRaceEnclosure E a (fun _ : Fin 1 ↦ i) H α
    (fun _ ↦ lo) (fun _ ↦ hi) good
  failure : ℝ
  failure_bound : μ.real goodᶜ ≤ failure

namespace ArrivalEnvelope
variable {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {i : Fin (N a)} {H : ℝ≥0} {α : ℝ}
  (Q : ArrivalEnvelope E a i H α)

def lowerChance : ℝ := max 0 (μ.real {ω |
  movingFirstHit H.coe_nonneg (nativeRate E a) Q.lo Q.lower_integrable
    (activity E.observed a 0 ω i) α (nativeDriver E a (.inr (.inl i)) H ω) ≤ H} -
      Q.failure)

def upperChance : ℝ := min 1 (μ.real {ω |
  movingFirstHit H.coe_nonneg (nativeRate E a) Q.hi Q.upper_integrable
    (activity E.observed a 0 ω i) α (nativeDriver E a (.inr (.inl i)) H ω) ≤ H} +
      Q.failure)

/-- The comparison has a measurable first hit even with its random native
start and original adapted driver; its displayed probabilities are genuine
event probabilities. -/
theorem comparison_hit_measurable (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) :
    Measurable (fun ω ↦ movingFirstHit H.coe_nonneg (nativeRate E a) T hT
      (activity E.observed a 0 ω i) α (nativeDriver E a (.inr (.inl i)) H ω)) := by
  apply (compactFirstHit_measurable H.coe_nonneg α).comp
  exact ou_path_measurable H.coe_nonneg (nativeRate E a) 0
    (fun ω ↦ activity E.observed a 0 ω i) _
    (((activity_adapted E.observed a i 0).mono (ℱ.le 0)).measurable)
    ((nativeDriver_measurable E a (.inr (.inl i)) H).add measurable_const)

/-- Full-learning bounds with arbitrary entering states and original
adapted loading. Targets need be enclosed only before the actual arrival;
no independence of the preparation, innovation or enclosure is required. -/
theorem bounds : Q.lowerChance ≤ nativePassage E a i H α ∧
    nativePassage E a i H α ≤ Q.upperChance := by
  let x : Fin 1 → Ω → C(HorizonTime (H : ℝ), ℝ) :=
    fun _ ↦ nativeActivityPath E a i H
  let lower : Fin 1 → Ω → C(HorizonTime (H : ℝ), ℝ) := fun _ ω ↦
    movingScalar H.coe_nonneg (nativeRate E a) Q.lo Q.lower_integrable
      (activity E.observed a 0 ω i) (nativeDriver E a (.inr (.inl i)) H ω)
  let upper : Fin 1 → Ω → C(HorizonTime (H : ℝ), ℝ) := fun _ ω ↦
    movingScalar H.coe_nonneg (nativeRate E a) Q.hi Q.upper_integrable
      (activity E.observed a 0 ω i) (nativeDriver E a (.inr (.inl i)) H ω)
  have hc : ∀ᵐ ω ∂μ, ω ∈ Q.good → RacePrefixComparison H α
      (fun j ↦ x j ω) (fun j ↦ lower j ω) (fun j ↦ upper j ω) := by
    filter_upwards [native_adapted_activity_dynamics E a i H Q.floor Q.upper_wall]
      with ω hd hgood
    have h := movingScalar_race_prefix H α (nativeRate E a)
      (fun _ : Fin 1 ↦ nativeActivityPath E a i H ω)
      (fun _ ↦ nativeDriver E a (.inr (.inl i)) H ω)
      (fun _ s ↦ target E.observed a s.toNNReal ω i)
      (fun _ ↦ Q.lo) (fun _ ↦ Q.hi)
      (fun _ ↦ Q.lower_integrable) (fun _ ↦ Q.upper_integrable)
      (fun _ ↦ hd) (Q.enclosure ω hgood)
    simpa only [x, lower, upper, nativeActivityPath, ContinuousMap.coe_mk,
      Real.toNNReal_zero] using h
  have h := prefix_race_probability μ H α x lower upper Q.good Q.failure
    Q.failure_bound hc 0 (fun j ↦ Fin.elim0 j)
  simpa only [raceEvent, mem_ofPred_eq, Fin.forall_fin_zero, and_true,
    x, lower, upper, lowerChance, upperChance, movingFirstHit, nativePassage,
    nativeConceptTimes, compactFirstHit_horizon_iff] using h

end ArrivalEnvelope
end
end MindFormal.CompanionSearch
