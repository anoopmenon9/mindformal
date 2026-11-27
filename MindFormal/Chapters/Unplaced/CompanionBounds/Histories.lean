/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.CompanionBounds.KilledSurvival
import MindFormal.Tools.CompanionBounds.Iteration
import MindFormal.Chapters.Ch03
import MindFormal.Chapters.Ch14.RecordTotalVariation
import MindTag

/-! Complete-history comparisons. A state contraction, storage survival and
mixing in law use their respective explicit hypotheses. The continuous
killed transition is defined from a family of path laws over all starts;
no Markov property of an unaugmented physical state is asserted. -/

namespace MindFormal.CompanionBounds
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- 03.2.6: the safe-path probability equals the total mass of the defined
killed endpoint transition. When these transitions form the supplied stopped
Markov semigroup this is exactly its survival function. The path family,
not a single selected start's scalar process, determines the kernel. -/
@[clause "03.2" 6]
theorem result_03_2_6 {S : Type*} [MeasurableSpace S]
    (B : Set S) (M : StoppedHistorySemigroup S B) (t : ℝ≥0) (x : S) :
    killedTransition M.paths B t (M.safe_measurable t) x univ =
      M.paths x {z | ∀ u ≤ t, z u ∈ B} :=
  stopped_semigroup_survival M t x

/-- 05.1.1: a supplied contraction controls the distance between the two
coupled iterated states at every horizon; it assumes no native contraction. -/
@[clause "05.1" 1]
theorem result_05_1_1 {S : Type*} [PseudoMetricSpace S] (F : S → S) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (hF : ∀ x y, dist (F x) (F y) ≤ r * dist x y)
    (n : ℕ) (x y : S) :
    dist (F^[n] x) (F^[n] y) ≤ r ^ n * dist x y :=
  iterate_distance dist F hr.1 hF n x y

/-- 05.1.2: for a complete safe entering history, the actual finite chain
law tests every history, including the terminal one, and has Q-power mass
for Qf=1_B P(1_B f). Both clocks belong to the supplied history space. -/
@[clause "05.1" 2]
theorem result_05_1_2 {S : Type*} [MeasurableSpace S] (P : Kernel S S)
    [IsMarkovKernel P] {B : Set S} (hB : MeasurableSet B)
    (n : ℕ) (x : S) (hx : x ∈ B) :
    Kernel.partialTraj (X := fun _ ↦ S) (chainKernel P) 0 n (fun _ ↦ x)
      {z | ∀ i, z i ∈ B} = (storageStep P B)^[n] 1 x := by
  rw [MindFormal.result_03_2_clause_2 P hB]
  have h := congrFun (storage_power_indicator P B n) x
  rw [indicator_of_mem hx] at h
  exact h.symm

/-- The Markov transition on probability laws of complete histories. -/
def historyLawStep {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (ρ : ProbabilityMeasure S) : ProbabilityMeasure S :=
  ⟨P ∘ₘ (ρ : Measure S), inferInstance⟩

/-- 05.1.3: an explicitly supplied Markov total-variation contraction
iterates to forgetting in distribution. No native mixing is asserted. -/
@[clause "05.1" 3]
theorem result_05_1_3 {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hP : ∀ μ ν : ProbabilityMeasure S,
      RecordTotalVariation.tv (historyLawStep P μ : Measure S)
        (historyLawStep P ν : Measure S) ≤
        r * RecordTotalVariation.tv (μ : Measure S) (ν : Measure S))
    (n : ℕ) (μ ν : ProbabilityMeasure S) :
    RecordTotalVariation.tv ((historyLawStep P)^[n] μ : Measure S)
      ((historyLawStep P)^[n] ν : Measure S) ≤
      r ^ n * RecordTotalVariation.tv (μ : Measure S) (ν : Measure S) := by
  exact iterate_distance
    (fun μ ν : ProbabilityMeasure S ↦ RecordTotalVariation.tv (μ : Measure S) (ν : Measure S))
    (historyLawStep P) hr.1 hP n μ ν

/-- 05.1.5: uniform one-step killing gives geometric storage survival. -/
@[clause "05.1" 5]
theorem result_05_1_5 {S : Type*} [MeasurableSpace S] (P : Kernel S S)
    {B : Set S} (hB : MeasurableSet B) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hkill : ∀ x, storageStep P B 1 x ≤ ENNReal.ofReal (1 - ε)) (n : ℕ) (x : S) :
    0 ≤ 1 - ε ∧ (storageStep P B)^[n] 1 x ≤ ENNReal.ofReal (1 - ε) ^ n :=
  ⟨sub_nonneg.mpr hε.2, storage_geometric P hB _ hkill n x⟩

/-- 05.1.6: a nonempty stochastic invariant safe subset supplies unit
survival at every finite test and at the limit, from every history in it. -/
@[clause "05.1" 6]
theorem result_05_1_6 {S : Type*} [MeasurableSpace S] (P : Kernel S S)
    [IsMarkovKernel P] {B A : Set S} (hB : MeasurableSet B) (hA : MeasurableSet A)
    (hne : A.Nonempty) (hAB : A ⊆ B) (hinv : ∀ x ∈ A, P x A = 1) :
    (∀ n x, x ∈ A → (storageStep P B)^[n] 1 x = 1) ∧
      (∀ x ∈ A, (⨅ n, (storageStep P B)^[n] 1 x) = 1) ∧
      ∃ x ∈ A, ∀ n, (storageStep P B)^[n] 1 x = 1 := by
  obtain ⟨hf, hi⟩ := storage_invariant P hB hA hAB hinv
  obtain ⟨x, hx⟩ := hne
  exact ⟨hf, hi, x, hx, fun n ↦ hf n x hx⟩

/-- Protocol exclusion quantifies over every admitted continuation and its
actual tested-hit event. It is not a verdict about an untested alternative. -/
def protocolExcluded {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (admitted : I → Prop) (law : (i : I) → Measure (Ω i)) (hit : (i : I) → Set (Ω i)) : Prop :=
  ∀ i, admitted i → law i (hit i) = 0

/-- 11.1.1: the protocol-family definition, for the actual tested event. -/
@[clause "11.1" 1]
theorem result_11_1_1 {I : Type*} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (admitted : I → Prop) (law : (i : I) → Measure (Ω i)) (hit : (i : I) → Set (Ω i)) :
    protocolExcluded admitted law hit ↔ ∀ i, admitted i → law i (hit i) = 0 := Iff.rfl

/-- 11.1.2: every admitted complete-history continuation whose actual
transition preserves the safe subset has zero finite-horizon hit chance and
zero eventual hit chance (one minus its limiting survival). -/
theorem markov_invariant_exclusion {I S : Type*} [MeasurableSpace S]
    (admitted : I → Prop) (P : I → Kernel S S) [∀ i, IsMarkovKernel (P i)]
    {B A : Set S} (hB : MeasurableSet B) (hA : MeasurableSet A) (hAB : A ⊆ B)
    (start : I → S) (hstart : ∀ i, admitted i → start i ∈ A)
    (hinv : ∀ i, admitted i → ∀ x ∈ A, P i x A = 1) :
    ∀ i, admitted i →
      (∀ n, Kernel.partialTraj (X := fun _ ↦ S) (chainKernel (P i)) 0 n
        (fun _ ↦ start i) {z | ∀ j, z j ∈ B} = 1) ∧
      1 - (⨅ n, (storageStep (P i) B)^[n] 1 (start i)) = 0 := by
  intro i hi
  obtain ⟨hf, hlim⟩ := storage_invariant (P i) hB hA hAB (hinv i hi)
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [result_05_1_2 (P i) hB n (start i) (hAB (hstart i hi))]
    exact hf n _ (hstart i hi)
  · rw [hlim _ (hstart i hi), tsub_self]

/-- 11.1.2: an invariant predicate on actual complete safe histories certifies
zero tested-hit probability for every admitted continuation. The flow may
retain the entire original sample and both clocks, and need not be Markov.
Invariance is a preservation certificate from every entering safe history,
not a supplied zero-probability hit or desired response. -/
@[clause "11.1" 2]
theorem result_11_1_2 {I S T : Type*} {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)]
    (admitted : I → Prop) (law : (i : I) → Measure (Ω i))
    (flow : (i : I) → Ω i → T → S → S) (start : (i : I) → Ω i → S)
    {A B : Set S} (hAB : A ⊆ B)
    (hstart : ∀ i, admitted i → ∀ᵐ ω ∂law i, start i ω ∈ A)
    (hinv : ∀ i, admitted i → ∀ᵐ ω ∂law i,
      ∀ t x, x ∈ A → flow i ω t x ∈ A) :
    protocolExcluded admitted law
      (fun i ↦ {ω | ∃ t, flow i ω t (start i ω) ∉ B}) := by
  intro i hi
  have hn : ∀ᵐ ω ∂law i, ω ∉ {ω | ∃ t, flow i ω t (start i ω) ∉ B} := by
    filter_upwards [hstart i hi, hinv i hi] with ω hs hv
    rintro ⟨t, ht⟩
    exact ht (hAB (hv t _ hs))
  simpa only [ae_iff, not_not, Set.mem_ofPred_eq] using hn

end
end MindFormal.CompanionBounds
