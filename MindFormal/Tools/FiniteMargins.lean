import MindFormal.Tools.SequentialEvents
set_option linter.style.header false

/-! Finite signed contrasts, threshold sets and probability enclosures. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- A finite contrast pays the absolute coefficient times each error. Correlation
and cancellation assumptions are unnecessary. -/
theorem finite_contrast_error {A : Type*} [Fintype A] (γ x y e : A → ℝ)
    (he : ∀ a, |x a - y a| ≤ e a) :
    |(∑ a, γ a * x a) - ∑ a, γ a * y a| ≤ ∑ a, |γ a| * e a := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (he a) (abs_nonneg _)

/-- A strict margin transfers either sign; equality at the boundary earns no sign. -/
theorem margin_sign {x y e : ℝ} (he : |x - y| ≤ e) (hm : e < |y|) :
    (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
  have hh := abs_le.mp he
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [abs_of_neg hy] at hm
    have hx : x < 0 := by linarith [hh.2]
    simp [hx, hy, not_lt_of_ge hx.le, not_lt_of_ge hy.le]
  · simp only [abs_zero] at hm
    exact (not_lt_of_ge ((abs_nonneg _).trans he) hm).elim
  · rw [abs_of_pos hy] at hm
    have hx : 0 < x := by linarith [hh.1]
    simp [hx, hy, not_lt_of_ge hx.le, not_lt_of_ge hy.le]

/-- A uniform coordinate enclosure gives inner and outer threshold sets. -/
theorem threshold_sandwich {A : Type*} (x y e : A → ℝ) (bar : ℝ)
    (he : ∀ a, |x a - y a| ≤ e a) :
    {a | bar + e a ≤ y a} ⊆ {a | bar ≤ x a} ∧
    {a | bar ≤ x a} ⊆ {a | bar - e a ≤ y a} := by
  constructor <;> intro a ha <;> have hh := abs_le.mp (he a)
  · change bar ≤ x a
    change bar + e a ≤ y a at ha
    linarith [hh.1]
  · change bar - e a ≤ y a
    change bar ≤ x a at ha
    linarith [hh.2]

/-- A common high-probability error event sandwiches a strict positive decision's
probability between the two comparison margins. The reference may vary across
preparations; it need not be independent of the error event. -/
theorem margin_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x y e : Ω → ℝ)
    (good : Set Ω) (hg : MeasurableSet good) (ε : ℝ)
    (hmass : 1 - ε ≤ μ.real good)
    (he : ∀ ω ∈ good, |x ω - y ω| ≤ e ω) :
    max 0 (μ.real {ω | e ω < y ω} - ε) ≤ μ.real {ω | 0 < x ω} ∧
      μ.real {ω | 0 < x ω} ≤ min 1 (μ.real {ω | -e ω ≤ y ω} + ε) := by
  have hbad : μ.real goodᶜ ≤ ε := by
    have hc := probReal_add_probReal_compl (μ := μ) hg
    linarith
  have hlo : {ω | e ω < y ω} ⊆ {ω | 0 < x ω} ∪ goodᶜ := by
    intro ω hω
    by_cases h : ω ∈ good
    · left
      have := (abs_le.mp (he ω h)).1
      change e ω < y ω at hω
      change 0 < x ω
      linarith
    · exact Or.inr h
  have hhi : {ω | 0 < x ω} ⊆ {ω | -e ω ≤ y ω} ∪ goodᶜ := by
    intro ω hω
    by_cases h : ω ∈ good
    · left
      have := (abs_le.mp (he ω h)).2
      change 0 < x ω at hω
      change -e ω ≤ y ω
      linarith
    · exact Or.inr h
  constructor
  · apply max_le measureReal_nonneg
    have h := (measureReal_mono (μ := μ) hlo).trans (measureReal_union_le _ _)
    linarith
  · apply le_min measureReal_le_one
    exact ((measureReal_mono hhi).trans (measureReal_union_le _ _)).trans
      (add_le_add_right hbad _)

end
end MindFormal
