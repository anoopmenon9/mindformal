import MindFormal.Tools.A760RecallComparison.CondBracket
set_option linter.style.header false

/-! A conditional tail bound at a threshold known in advance. If, for every fixed nonnegative
level, the conditional probability that a variable exceeds it is at most a continuous bound at
that level, then the same holds with the level replaced by any nonnegative threshold measurable
for the conditioning information. The proof restricts to the information's events where the
threshold exceeds a rational level and lets the levels increase to the threshold. -/

namespace MindFormal.A760RecallComparison
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- On an event of the information, inclusion of events orders their conditional probabilities. -/
theorem condProb_mono_on (hm : m ≤ mΩ) {B S S' : Set Ω} (hB : MeasurableSet[m] B)
    (hS : MeasurableSet S) (hS' : MeasurableSet S') (h : ∀ ω ∈ B, ω ∈ S → ω ∈ S') :
    ∀ᵐ ω ∂μ, ω ∈ B → condProb m μ S ω ≤ condProb m μ S' ω := by
  have hle : B.indicator (S.indicator fun _ ↦ (1 : ℝ)) ≤ᵐ[μ]
      B.indicator (S'.indicator fun _ ↦ (1 : ℝ)) := by
    refine ae_of_all _ fun ω ↦ ?_
    by_cases hb : ω ∈ B
    · simp only [indicator_of_mem hb]
      by_cases hs : ω ∈ S
      · simp only [indicator_of_mem hs, indicator_of_mem (h ω hb hs), le_refl]
      · simp only [indicator_of_notMem hs]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    · simp only [indicator_of_notMem hb, le_refl]
  have hmono := condExp_mono (m := m) ((integrable_ind (μ := μ) hS).indicator (hm B hB))
    ((integrable_ind (μ := μ) hS').indicator (hm B hB)) hle
  filter_upwards [hmono, condExp_indicator (integrable_ind (μ := μ) hS) hB,
    condExp_indicator (integrable_ind (μ := μ) hS') hB] with ω h1 h2 h3 hb
  rw [h2, h3, indicator_of_mem hb, indicator_of_mem hb] at h1
  exact h1

/-- The rational level `⌊(k+1)a⌋/(k+1)` below `a`. -/
def level (a : ℝ) (k : ℕ) : ℚ := (⌊((k : ℝ) + 1) * a⌋ : ℚ) / ((k : ℚ) + 1)

theorem level_cast (a : ℝ) (k : ℕ) :
    (level a k : ℝ) = (⌊((k : ℝ) + 1) * a⌋ : ℝ) / ((k : ℝ) + 1) := by
  simp [level]

theorem level_le (a : ℝ) (k : ℕ) : (level a k : ℝ) ≤ a := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [level_cast, div_le_iff₀ hk]
  linarith [Int.floor_le (((k : ℝ) + 1) * a)]

theorem level_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : (0 : ℝ) ≤ level a k := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [level_cast]
  have hf : (0 : ℤ) ≤ ⌊((k : ℝ) + 1) * a⌋ := Int.floor_nonneg.mpr (by positivity)
  exact div_nonneg (by exact_mod_cast hf) hk.le

/-- Rational levels increasing to a real. -/
theorem tendsto_level (a : ℝ) : Tendsto (fun k ↦ (level a k : ℝ)) atTop (𝓝 a) := by
  have hk (k : ℕ) : (0 : ℝ) < k + 1 := by positivity
  have hlo (k : ℕ) : a - 1 / ((k : ℝ) + 1) ≤ (level a k : ℝ) := by
    rw [level_cast, le_div_iff₀ (hk k), sub_mul, one_div, inv_mul_cancel₀ (hk k).ne']
    linarith [Int.sub_one_lt_floor (((k : ℝ) + 1) * a)]
  have hl : Tendsto (fun k : ℕ ↦ a - 1 / ((k : ℝ) + 1)) atTop (𝓝 a) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using (tendsto_const_nhds (x := a)).sub this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlo (level_le a)

/-- The conditional tail at a threshold measurable for the information. -/
theorem condProb_random_threshold (hm : m ≤ mΩ) {Y : Ω → ℝ} (hY : Measurable Y) {a : Ω → ℝ}
    (ha : Measurable[m] a) (ha0 : ∀ ω, 0 ≤ a ω) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ q : ℝ, 0 ≤ q → condProb m μ {ω | q ≤ Y ω} ≤ᵐ[μ] fun _ ↦ φ q) :
    condProb m μ {ω | a ω ≤ Y ω} ≤ᵐ[μ] fun ω ↦ φ (a ω) := by
  have hS : MeasurableSet {ω | a ω ≤ Y ω} := measurableSet_le (ha.mono hm le_rfl) hY
  have hq (q : ℚ) : ∀ᵐ ω ∂μ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ a ω →
      condProb m μ {ω | a ω ≤ Y ω} ω ≤ φ q := by
    by_cases hq0 : 0 ≤ (q : ℝ)
    · have hB : MeasurableSet[m] {ω | (q : ℝ) ≤ a ω} := measurableSet_le measurable_const ha
      have hon := condProb_mono_on (μ := μ) hm hB hS (measurableSet_le measurable_const hY)
        (fun ω hb hs ↦ le_trans (show (q : ℝ) ≤ a ω from hb) hs)
      filter_upwards [hon, h q hq0] with ω h1 h2 _ hqa
      exact (h1 hqa).trans h2
    · exact ae_of_all _ fun _ h ↦ absurd h hq0
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  have ht := (hφ.tendsto (a ω)).comp (tendsto_level (a ω))
  exact ge_of_tendsto ht (Eventually.of_forall fun k ↦
    hω (level (a ω) k) (level_nonneg (ha0 ω) k) (level_le (a ω) k))

end
end MindFormal.A760RecallComparison
