import MindFormal.Tools.A699Shared.IndependentCount
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

def realCount (E : I → Set Ω) (ω : Ω) : ℝ :=
  ∑ i, (E i).indicator (fun _ ↦ (1 : ℝ)) ω

omit [MeasurableSpace Ω] in
theorem realCount_eq (E : I → Set Ω) (ω : Ω) : realCount E ω = (successes E ω).card := by
  simp only [realCount, Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one, successes]

theorem realCount_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (E : I → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) : Integrable (realCount E) μ :=
  integrable_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hE i)

theorem realCount_integral (μ : Measure Ω) [IsFiniteMeasure μ] (E : I → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) : ∫ ω, realCount E ω ∂μ = ∑ i, μ.real (E i) := by
  unfold realCount
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ integral_indicator_one (hE i)
  · exact fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hE i)

/-- Markov's count bound, with no independence requirement. -/
theorem count_probability_upper (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) {m : ℕ} (hm : 0 < m) :
    μ.real (countEvent E m) ≤ min 1 ((∑ i, μ.real (E i)) / m) := by
  have hS := countEvent_measurable E hE m
  have hi := (integrable_const (1 : ℝ) (μ := μ)).indicator hS
  have h := integral_mono (hi.const_mul (m : ℝ)) (realCount_integrable μ E hE) (by
    intro ω
    dsimp only
    rw [realCount_eq]
    by_cases hω : ω ∈ countEvent E m
    · rw [indicator_of_mem hω, mul_one]
      exact_mod_cast hω
    · rw [indicator_of_notMem hω, mul_zero]
      positivity)
  rw [integral_const_mul, integral_indicator_const _ hS, smul_eq_mul, mul_one,
    realCount_integral μ E hE] at h
  refine le_min measureReal_le_one ((le_div_iff₀ (by exact_mod_cast hm)).mpr ?_)
  simpa only [mul_comm] using h

/-- A count is at most m-1 off the count event and at most N on it.
Integrating yields the dependence-free guarded lower bound in SF11. -/
theorem count_probability_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) {m : ℕ}
    (hN : m ≤ Fintype.card I) :
    max 0 ((∑ i, μ.real (E i)) - ((m : ℝ) - 1)) / (Fintype.card I - m + 1 : ℝ) ≤
      μ.real (countEvent E m) := by
  have hS := countEvent_measurable E hE m
  have hi := (integrable_const (1 : ℝ) (μ := μ)).indicator hS
  have hc : (0 : ℝ) < Fintype.card I - m + 1 := by
    have hh : (m : ℝ) ≤ Fintype.card I := by exact_mod_cast hN
    linarith
  have h := integral_mono (realCount_integrable μ E hE)
    ((integrable_const ((m : ℝ) - 1)).add (hi.const_mul (Fintype.card I - m + 1 : ℝ))) (by
      intro ω
      dsimp only [Pi.add_apply]
      rw [realCount_eq]
      by_cases hω : ω ∈ countEvent E m
      · rw [indicator_of_mem hω, mul_one]
        have hh : ((successes E ω).card : ℝ) ≤ Fintype.card I := by
          exact_mod_cast Finset.card_le_univ (successes E ω)
        linarith
      · rw [indicator_of_notMem hω, mul_zero, add_zero]
        have hh : (successes E ω).card + 1 ≤ m := Nat.succ_le_iff.mpr (lt_of_not_ge hω)
        have hh' : ((successes E ω).card : ℝ) + 1 ≤ m := by exact_mod_cast hh
        linarith)
  dsimp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const,
    integral_const_mul, integral_indicator_const _ hS, realCount_integral μ E hE,
    probReal_univ, one_smul, smul_eq_mul, mul_one] at h
  apply (div_le_iff₀ hc).mpr
  apply max_le (mul_nonneg ENNReal.toReal_nonneg hc.le)
  dsimp only [Measure.real] at h ⊢
  nlinarith

omit [MeasurableSpace Ω] in
theorem countEvent_subsets (E : I → Set Ω) (m : ℕ) :
    countEvent E m = ⋃ s ∈ Finset.powersetCard m (Finset.univ : Finset I), ⋂ i ∈ s, E i := by
  ext ω
  simp only [mem_iUnion, mem_iInter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · intro hω
    obtain ⟨s, hs, hm⟩ := Finset.exists_subset_card_eq hω
    exact ⟨s, hm, fun i hi ↦ (Finset.mem_filter.mp (hs hi)).2⟩
  · rintro ⟨s, hs, he⟩
    change m ≤ (successes E ω).card
    rw [← hs]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he i hi⟩

/-- The simultaneous count requires a successful subset of size m.
Independence prices each subset; the union gives the printed SF12
combinatorial bound, with no false monotonicity claim for that bound. -/
theorem independent_count_union_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : I → Set Ω) (hi : iIndepSet E μ) {p : ℝ}
    (hE : ∀ i, μ.real (E i) ≤ p) (m : ℕ) :
    μ.real (countEvent E m) ≤ min 1 ((Fintype.card I).choose m * p ^ m) := by
  apply le_min measureReal_le_one
  rw [countEvent_subsets]
  apply (measureReal_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _s ∈ Finset.powersetCard m (Finset.univ : Finset I), p ^ m := by
      apply Finset.sum_le_sum
      intro s hs
      have he := congrArg ENNReal.toReal (hi.meas_biInter s)
      simp only [ENNReal.toReal_prod, ← measureReal_def] at he
      rw [he, ← (Finset.mem_powersetCard.mp hs).2, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ hE i)
    _ = _ := by simp [Finset.card_powersetCard]

end
end MindFormal.A699Shared
