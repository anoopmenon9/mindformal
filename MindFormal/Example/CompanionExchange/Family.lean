import MindFormal.Example.CompanionExchange.Intermediate

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal

def deliveryRange (K : Fin 2 → ℝ) : Prop := ∀ j, K j ∈ Icc (1/25 : ℝ) (4/5)

theorem unitBounds {K : Fin 2 → ℝ} (h : deliveryRange K) : ∀ j, K j ∈ Icc (0 : ℝ) 1 := by
  intro j
  exact ⟨by linarith [(h j).1], by linarith [(h j).2]⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : PairSource → ℝ≥0 → Ω → ℝ}

def lowGroup : PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 4) (fun _ ↦ 2)
    (fun _ ↦ Unit) (fun _ ↦ Unit) PairSource :=
  exchangeGroup (ε := epsilon) (K := fun _ ↦ 1/25) (by norm_num [epsilon])
    (by norm_num [epsilon]) (fun _ ↦ by norm_num)

def highGroup : PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 4) (fun _ ↦ 2)
    (fun _ ↦ Unit) (fun _ ↦ Unit) PairSource :=
  exchangeGroup (ε := epsilon) (K := fun _ ↦ 4/5) (by norm_num [epsilon])
    (by norm_num [epsilon]) (fun _ ↦ by norm_num)

def rangeGroup (K : Fin 2 → ℝ) (hK : deliveryRange K) :
    PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 4) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) PairSource :=
  exchangeGroup (ε := epsilon) (by norm_num [epsilon]) (by norm_num [epsilon]) (unitBounds hK)

/-- The entire low-delivery experiment, with its prepared native family,
positive original-source event, prospective judgments, two-allocation
Pareto comparison and full unit-good price test. -/
def ReturnFamily (hB : BrownianFiltration μ ℱ B) : Prop :=
  ∃ r : PrimitiveGroup.NativeContinuation (lowGroup (μ := μ) (ℱ := ℱ)) hB,
    ∃ L : r.Regulator, ∃ good : Set Ω, MeasurableSet good ∧
      1 - exchangeFailure ≤ μ.real good ∧ ∀ ω ∈ good, ReturnOutcome L ω

def RetainFamily (hB : BrownianFiltration μ ℱ B) : Prop :=
  ∃ r : PrimitiveGroup.NativeContinuation (highGroup (μ := μ) (ℱ := ℱ)) hB,
    ∃ L : r.Regulator, ∃ good : Set Ω, MeasurableSet good ∧
      1 - exchangeFailure ≤ μ.real good ∧ ∀ ω ∈ good, RetainOutcome L ω

def IntermediateFamily (hB : BrownianFiltration μ ℱ B) (K : Fin 2 → ℝ)
    (hK : deliveryRange K) : Prop :=
  ∃ r : PrimitiveGroup.NativeContinuation (rangeGroup (μ := μ) (ℱ := ℱ) K hK) hB,
    ∃ L : r.Regulator, ∃ good : Set Ω, MeasurableSet good ∧
      1 - exchangeFailure ≤ μ.real good ∧ ∀ ω ∈ good, IntermediateOutcome L ω

theorem return_family (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) : ReturnFamily hB := by
  obtain ⟨r, L, good, hgm, hprob, ht⟩ := native_family_exists (fun _ ↦ 1/25)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hB hnull
  refine ⟨r, L, good, hgm, hprob, ?_⟩
  intro ω hω
  obtain ⟨P, T⟩ := ht ω hω
  exact return_outcome P T (fun _ ↦ rfl)

theorem retain_family (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) : RetainFamily hB := by
  obtain ⟨r, L, good, hgm, hprob, ht⟩ := native_family_exists (fun _ ↦ 4/5)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hB hnull
  refine ⟨r, L, good, hgm, hprob, ?_⟩
  intro ω hω
  obtain ⟨P, T⟩ := ht ω hω
  exact retain_outcome P T (fun _ ↦ rfl)

theorem intermediate_family (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (K : Fin 2 → ℝ) (hK : deliveryRange K) : IntermediateFamily hB K hK := by
  obtain ⟨r, L, good, hgm, hprob, ht⟩ := native_family_exists K (unitBounds hK)
    (fun j ↦ (hK j).2) hB hnull
  refine ⟨r, L, good, hgm, hprob, ?_⟩
  intro ω hω
  obtain ⟨P, T⟩ := ht ω hω
  exact intermediate_outcome P T

theorem exchangeFailure_lt_one : exchangeFailure < 1 := by
  have h : (112 : ℝ) < Real.exp (5*10^10 : ℝ) := by
    linarith [Real.add_one_le_exp (5*10^10 : ℝ)]
  rw [exchangeFailure, Real.exp_neg]
  change (112 : ℝ) / Real.exp (5*10^10 : ℝ) < 1
  exact (div_lt_one (Real.exp_pos _)).mpr h

end
end MindFormal.CompanionExchange
