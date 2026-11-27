import MindTag
import MindFormal.Tools.A595Trade.ClearingFull
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Trade
noncomputable section
open Finset
attribute [local instance] Classical.propDecidable

/-- 18.12.3, L596. P: positive quasilinear whole-bundle scales, distinct ranked cutoffs, 0<K<N, affordable demand and a comparison relation on the entire asserted binary-holding/cash budget domain. H: the learned weak bundle order equals c(bh+money) on that full domain, including both choices. C: demand maximization is exactly cutoff-compatible assignment; clearing is exactly the closed interval between the two boundary cutoffs, with compatible indifferent endpoints and no outside clearing; the target is the top K; missing top holders equal excess lower holders and are the minimum number of physical unit reallocations, achieved by a direct route. This theorem is stronger than the nonnegative-cutoff instance; a finite taught menu alone supports only its tested comparisons, not these quantified full-budget premises. -/
@[clause "18.12" 3]
theorem result_18_12_3_L596 {N K : ℕ} (hK : 0 < K) (hKN : K < N)
    (c b wealth : ℕ → ℝ) (price : ℝ)
    (pref : ℕ → (Bool × ℝ) → (Bool × ℝ) → Prop)
    (hc : ∀ i < N, 0 < c i) (hb : StrictMonoOn b (Set.Iio N))
    (hw : ∀ i < N, 0 ≤ wealth i) (haff : ∀ i < N, price ≤ wealth i)
    (learned : ∀ i < N, LearnedOrder (c i) (b i) price (wealth i) (pref i)) :
    (Clears b price N K ↔ b (N-K-1) ≤ price ∧ price ≤ b (N-K)) ∧
      (∀ h : Finset ℕ, h ⊆ range N →
        ((∀ i < N, ∀ z, Budget price (wealth i) z →
          pref i z (ChosenBundle price (wealth i) (i ∈ h))) ↔ DemandCompatible b price h N)) ∧
      (∀ initial : Finset ℕ, initial.card = K →
        missing (top N K) initial = (initial \ top N K).card ∧
        (∃ xs, DirectRoute (top N K) initial xs ∧ xs.length = missing (top N K) initial) ∧
        (∀ xs, UnitRoute initial xs (top N K) → missing (top N K) initial ≤ xs.length)) := by
  refine ⟨clearing_interval hK hKN hb, ?_, ?_⟩
  · intro h hr
    constructor
    · intro hm
      constructor
      · intro i hi
        have hiN := mem_range.mp (hr hi)
        have hh := hm i hiN
        simp only [ChosenBundle, hi, ite_true] at hh
        exact (full_budget_demand (hc i hiN) (hw i hiN) (haff i hiN) (learned i hiN)).1.mp hh
      · intro i hi hin
        have hh := hm i hi
        simp only [ChosenBundle, hin, ite_false] at hh
        exact (full_budget_demand (hc i hi) (hw i hi) (haff i hi) (learned i hi)).2.mp hh
    · intro hd i hi
      by_cases hin : i ∈ h
      · simpa only [ChosenBundle, hin, ite_true] using
          (full_budget_demand (hc i hi) (hw i hi) (haff i hi) (learned i hi)).1.mpr (hd.1 i hin)
      · simpa only [ChosenBundle, hin, ite_false] using
          (full_budget_demand (hc i hi) (hw i hi) (haff i hi) (learned i hi)).2.mpr (hd.2 i hi hin)
  · intro initial hi
    have he : initial.card = (top N K).card := hi.trans (top_card hKN.le).symm
    exact ⟨missing_equals_excess he.symm, shortest_reallocation _ _ he,
      fun _ hr ↦ minimum_reallocation hr⟩

/-- 18.32.7, L596. P: positive quasilinear whole-bundle scales, distinct ranked cutoffs, 0<K<N, affordable demand and a comparison relation on the entire asserted binary-holding/cash budget domain. H: the learned weak bundle order equals c(bh+money) on that full domain, including both choices. C: demand maximization is exactly cutoff-compatible assignment; clearing is exactly the closed interval between the two boundary cutoffs, with compatible indifferent endpoints and no outside clearing; the target is the top K; missing top holders equal excess lower holders and are the minimum number of physical unit reallocations, achieved by a direct route. This theorem is stronger than the nonnegative-cutoff instance; a finite taught menu alone supports only its tested comparisons, not these quantified full-budget premises. -/
@[clause "18.32" 7]
theorem result_18_32_7_L596 {N K : ℕ} (hK : 0 < K) (hKN : K < N)
    (c b wealth : ℕ → ℝ) (price : ℝ)
    (pref : ℕ → (Bool × ℝ) → (Bool × ℝ) → Prop)
    (hc : ∀ i < N, 0 < c i) (hb : StrictMonoOn b (Set.Iio N))
    (hw : ∀ i < N, 0 ≤ wealth i) (haff : ∀ i < N, price ≤ wealth i)
    (learned : ∀ i < N, LearnedOrder (c i) (b i) price (wealth i) (pref i)) :
    (Clears b price N K ↔ b (N-K-1) ≤ price ∧ price ≤ b (N-K)) ∧
      (∀ h : Finset ℕ, h ⊆ range N →
        ((∀ i < N, ∀ z, Budget price (wealth i) z →
          pref i z (ChosenBundle price (wealth i) (i ∈ h))) ↔ DemandCompatible b price h N)) ∧
      (∀ initial : Finset ℕ, initial.card = K →
        missing (top N K) initial = (initial \ top N K).card ∧
        (∃ xs, DirectRoute (top N K) initial xs ∧ xs.length = missing (top N K) initial) ∧
        (∀ xs, UnitRoute initial xs (top N K) → missing (top N K) initial ≤ xs.length)) := by
  refine ⟨clearing_interval hK hKN hb, ?_, ?_⟩
  · intro h hr
    constructor
    · intro hm
      constructor
      · intro i hi
        have hiN := mem_range.mp (hr hi)
        have hh := hm i hiN
        simp only [ChosenBundle, hi, ite_true] at hh
        exact (full_budget_demand (hc i hiN) (hw i hiN) (haff i hiN) (learned i hiN)).1.mp hh
      · intro i hi hin
        have hh := hm i hi
        simp only [ChosenBundle, hin, ite_false] at hh
        exact (full_budget_demand (hc i hi) (hw i hi) (haff i hi) (learned i hi)).2.mp hh
    · intro hd i hi
      by_cases hin : i ∈ h
      · simpa only [ChosenBundle, hin, ite_true] using
          (full_budget_demand (hc i hi) (hw i hi) (haff i hi) (learned i hi)).1.mpr (hd.1 i hin)
      · simpa only [ChosenBundle, hin, ite_false] using
          (full_budget_demand (hc i hi) (hw i hi) (haff i hi) (learned i hi)).2.mpr (hd.2 i hi hin)
  · intro initial hi
    have he : initial.card = (top N K).card := hi.trans (top_card hKN.le).symm
    exact ⟨missing_equals_excess he.symm, shortest_reallocation _ _ he,
      fun _ hr ↦ minimum_reallocation hr⟩

end
end MindFormal.A595Trade
