import MindFormal.Tools.SparseAgreement.Waiting
set_option linter.style.header false

/-! Hazards of the selected population of actual first-hit survivors.
They are ratios of actual masses, with irrelevant zero-mass tails set to zero. -/

namespace MindFormal.SparseAgreement
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def populationHazard (μ : Measure Ω) (E : ℕ → Set Ω) (k : ℕ) : ℝ :=
  μ.real (E k \ E (k + 1)) / μ.real (E k)

theorem populationHazard_range (E : ℕ → Set Ω) (k : ℕ) :
    0 ≤ populationHazard μ E k ∧ populationHazard μ E k ≤ 1 := by
  constructor
  · exact div_nonneg measureReal_nonneg measureReal_nonneg
  · apply div_le_one_of_le₀
    · exact measureReal_mono sdiff_subset
    · exact measureReal_nonneg

theorem population_survival_step {E : ℕ → Set Ω}
    (hE : ∀ k, MeasurableSet (E k)) (hm : Antitone E) (k : ℕ) :
    μ.real (E (k + 1)) = (1 - populationHazard μ E k) * μ.real (E k) := by
  have hsub := hm (Nat.le_succ k)
  by_cases hz : μ.real (E k) = 0
  · have hz' : μ.real (E (k + 1)) = 0 :=
      le_antisymm ((measureReal_mono hsub).trans_eq hz) measureReal_nonneg
    simp [populationHazard, hz, hz']
  · rw [populationHazard, measureReal_sdiff hsub (hE (k + 1))]
    field_simp [hz]
    ring

theorem population_survival_product {E : ℕ → Set Ω}
    (hE : ∀ k, MeasurableSet (E k)) (hm : Antitone E) (hi : μ.real (E 0) = 1)
    (m : ℕ) : μ.real (E m) = survivalProduct (populationHazard μ E) m := by
  induction m with
  | zero => simpa [survivalProduct] using hi
  | succ m ih =>
    rw [population_survival_step hE hm m, ih]
    simp only [survivalProduct, Finset.prod_range_succ]
    exact mul_comm _ _

theorem population_first_hit_criterion {E : ℕ → Set Ω}
    (hE : ∀ k, MeasurableSet (E k)) (hm : Antitone E) (hi : μ.real (E 0) = 1) :
    μ (⋂ m, E m) = 0 ↔ ∑' k, logHazard (populationHazard μ E k) = ⊤ := by
  rw [← product_zero_iff_intersection_zero hE hm (population_survival_product hE hm hi)]
  exact survivalProduct_zero_iff_log_sum (populationHazard_range E)

end
end MindFormal.SparseAgreement
