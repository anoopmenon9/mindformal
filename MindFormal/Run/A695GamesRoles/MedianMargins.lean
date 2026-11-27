import MindFormal.Run.A695GamesRoles.Transfer
import MindFormal.Tools.A695GamesRoles.Median

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {H : ℝ≥0} (D : FiniteComparison E H)

def MedianMargins : Prop :=
  ∀ (first fourth : LabelHistory (N := N) D.count → ℝ),
    Measurable first → Measurable fourth → ∀ cut : ℝ,
    (max 0 ((μ.map D.labels).real {r | fourth r ≤ cut}-
        (μ.map D.labels).real {r | first r ≤ cut})-D.error ≤
      (μ.map (actualLabels E H D.count)).real {r | fourth r < first r}) ∧
    (∀ (complete0 complete3 : Set (LabelHistory (N := N) D.count)),
      MeasurableSet complete0 → MeasurableSet complete3 →
      ∀ d0 d3 : ℝ, 0 < d0 → 0 < d3 →
      d0 ≤ (μ.map (actualLabels E H D.count)).real complete0 →
      d0 ≤ (μ.map D.labels).real complete0 →
      d3 ≤ (μ.map (actualLabels E H D.count)).real complete3 →
      d3 ≤ (μ.map D.labels).real complete3 →
      (cond (μ.map D.labels) complete0).real {r | first r ≤ cut} <
        1/2-min 1 (2*D.error/d0) →
      1/2+min 1 (2*D.error/d3) <
        (cond (μ.map D.labels) complete3).real {r | fourth r ≤ cut} →
      (cond (μ.map (actualLabels E H D.count)) complete0).real {r | first r ≤ cut} < 1/2 ∧
      1/2 < (cond (μ.map (actualLabels E H D.count)) complete3).real {r | fourth r ≤ cut})

theorem finite_median_margins (floor : FloorOnly E) : MedianMargins D := by
  intro first fourth hm0 hm3 cut
  have he : MeasurableSet {r | fourth r < first r} := measurableSet_lt hm3 hm0
  have h0 : MeasurableSet {r | first r ≤ cut} := measurableSet_le hm0 measurable_const
  have h3 : MeasurableSet {r | fourth r ≤ cut} := measurableSet_le hm3 measurable_const
  constructor
  · have hr := median_decrease_probability (μ.map D.labels) first fourth cut
    have ha := D.event_error floor _ he
    linarith [(abs_le.mp ha).1]
  · intro complete0 complete3 hc0 hc3 d0 d3 hd0 hd3 ha0 hr0 ha3 hr3 low high
    have hn0 : (μ.map (actualLabels E H D.count)) complete0 ≠ 0 := by
      intro h
      rw [measureReal_def, h, ENNReal.toReal_zero] at ha0
      linarith
    have hn3 : (μ.map (actualLabels E H D.count)) complete3 ≠ 0 := by
      intro h
      rw [measureReal_def, h, ENNReal.toReal_zero] at ha3
      linarith
    have rn0 : (μ.map D.labels) complete0 ≠ 0 := by
      intro h
      rw [measureReal_def, h, ENNReal.toReal_zero] at hr0
      linarith
    have rn3 : (μ.map D.labels) complete3 ≠ 0 := by
      intro h
      rw [measureReal_def, h, ENNReal.toReal_zero] at hr3
      linarith
    have := cond_isProbabilityMeasure hn0
    have := cond_isProbabilityMeasure hn3
    have := cond_isProbabilityMeasure rn0
    have := cond_isProbabilityMeasure rn3
    have err0 := ((Page.totalVariation_attained
      (cond (μ.map (actualLabels E H D.count)) complete0)
      (cond (μ.map D.labels) complete0)).2 _ h0).trans
        (D.completion_error_lowerfree floor complete0 hc0 hd0 ha0 hr0)
    have err3 := ((Page.totalVariation_attained
      (cond (μ.map (actualLabels E H D.count)) complete3)
      (cond (μ.map D.labels) complete3)).2 _ h3).trans
        (D.completion_error_lowerfree floor complete3 hc3 hd3 ha3 hr3)
    exact strict_median_margins err0 err3 low high

end
end MindFormal.A695GamesRoles
