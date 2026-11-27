import MindFormal.Chapters.Ch08.A695LearningValue.DirectNativeEvent

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.ValueDelay
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair Direct
open scoped NNReal ENNReal BigOperators

def reference (a b : Fin 2) : ℝ := delayValue (rate b) (4 * rate b) (delay a)

theorem error_budget (b : Fin 2) : 2 * error (rate b) < 11 / 100000000 := by
  apply value_budget (by norm_num) (by norm_num)
  · unfold rate
    split_ifs <;> norm_num
  · unfold rate
    split_ifs <;> norm_num

theorem reference_changes :
    reference 1 0 - reference 0 0 ≤ -(3 / 20480 : ℝ) ∧
    (1 / 4800 : ℝ) < reference 1 1 - reference 0 1 := by
  have hh := delay_reference_margins.2
  norm_num [reference, rate, delay] at hh ⊢
  exact hh

theorem positive_probability_bill : 0 < (1 : ℝ) - 48 * Real.exp (-50) := by
  have hh := Real.add_one_le_exp (50 : ℝ)
  have hp := Real.exp_pos (50 : ℝ)
  rw [Real.exp_neg, ← one_div]
  have hb : (48 : ℝ) / Real.exp 50 < 1 := (div_lt_one hp).mpr (by linarith)
  simp only [div_eq_mul_inv, one_mul] at hb ⊢
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
    {epsilon : ℝ} {he : 0 < epsilon}
    {B : GroupSources → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    {r : PrimitiveGroup.NativeContinuation (group (μ := μ) (ℱ := ℱ) he) hB}

def read (L : r.Regulator) (a : Fin 2) (ω : Ω) (i : Fin 4) (b : Fin 2) : ℝ :=
  mindValue ((complete L).observed.path a 1 ω) i b ()

/-- The two native arms, their joint probability, complete reference
errors, and opposite element changes at the common finite read. -/
def PairedDelay (L : r.Regulator) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ 1 - 48 * Real.exp (-50) ≤ μ.real good ∧
    ∀ ω ∈ good,
      (∀ b i, |(read L 1 ω i b - read L 0 ω i b) - (reference 1 b - reference 0 b)| ≤
        2 * error (rate b)) ∧
      (∀ b, 2 * error (rate b) < 11 / 100000000) ∧
      (∀ i, read L 1 ω i 0 - read L 0 ω i 0 < 0 ∧
        0 < read L 1 ω i 1 - read L 0 ω i 1)

theorem paired_event (L : r.Regulator) (hmax : epsilon ≤ 1 / 1000000000000) : PairedDelay L := by
  obtain ⟨g0, hm0, hp0, hv0⟩ := read_event L hmax 0
  obtain ⟨g1, hm1, hp1, hv1⟩ := read_event L hmax 1
  refine ⟨g0 ∩ g1, hm0.inter hm1, ?_, ?_⟩
  · have hh := measureReal_union_add_inter (μ := μ) (s := g0) hm1
    have hb : μ.real (g0 ∪ g1) ≤ 1 := measureReal_le_one
    linarith
  · intro ω hω
    have hbound (b : Fin 2) (i : Fin 4) :
        |(read L 1 ω i b - read L 0 ω i b) - (reference 1 b - reference 0 b)| ≤
          2 * error (rate b) := by
      have h0 := hv0 ω hω.1 b i
      have h1 := hv1 ω hω.2 b i
      change |read L 0 ω i b - reference 0 b| ≤ error (rate b) at h0
      change |read L 1 ω i b - reference 1 b| ≤ error (rate b) at h1
      calc
        _ = |(read L 1 ω i b - reference 1 b) - (read L 0 ω i b - reference 0 b)| := by
          congr 1
          ring
        _ ≤ |read L 1 ω i b - reference 1 b| + |read L 0 ω i b - reference 0 b| := abs_sub _ _
        _ ≤ 2 * error (rate b) := by linarith
    refine ⟨hbound, error_budget, ?_⟩
    intro i
    have hp := abs_le.mp (hbound 0 i)
    have hm := abs_le.mp (hbound 1 i)
    have hb0 := error_budget 0
    have hb1 := error_budget 1
    constructor
    · linarith [reference_changes.1]
    · linarith [reference_changes.2]

/-- The numerical family is nonempty on the original finite Brownian
ground. Its native continuation and normal regulator are constructed;
neither the good event nor its verdict is assumed. -/
theorem constructed_delay_example (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ r : PrimitiveGroup.NativeContinuation
      (group (μ := μ) (ℱ := ℱ) (by norm_num : (0 : ℝ) < 1 / 1000000000000)) hB,
      ∃ L : r.Regulator, PairedDelay L := by
  obtain ⟨r, ⟨L⟩⟩ := native_exists (by norm_num : (0 : ℝ) < 1 / 1000000000000) hB hnull
  exact ⟨r, L, paired_event L le_rfl⟩

end
end MindFormal.A695LearningValue.ValueDelay
