import MindFormal.Tools.A617Market.ErgodicPointwise
import MindFormal.Tools.A617Market.Information
import MindFormal.Tools.A640Standards.KernelError

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A630GameLearning.Sequential
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
attribute [local instance] Classical.propDecidable

variable {X R Ω : Type*} [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace Ω]

/-- Projection and actual free conditioning commute, with failures kept
in the parent law. This holds also at zero mass without asserting positivity. -/
theorem conditional_projection (ν : Measure X) (f : X → R) (hm : Measurable f)
    (free : Set R) (hf : MeasurableSet free) :
    (cond ν (f ⁻¹' free)).map f = cond (ν.map f) free := by
  ext S hS
  rw [Measure.map_apply hm hS, cond_apply (hm hf), cond_apply hf,
    Measure.map_apply hm hf, Measure.map_apply hm (hf.inter hS)]
  rfl

/-- Exact free-encounter quotient for a computed full marked kernel.
The invariant-state hypothesis belongs to the native caller's state
transition; this sampling identity does not assert existence or mixing. -/
theorem free_quotient (K : Kernel X R) [IsMarkovKernel K]
    (π : Measure X) [IsProbabilityMeasure π]
    (free event : Set R) (hf : MeasurableSet free) (he : MeasurableSet event)
    (pos : 0 < (K ∘ₘ π).real free) :
    IsProbabilityMeasure (cond (K ∘ₘ π) free) ∧
      (cond (K ∘ₘ π) free).real event =
        (∫ z, (K z).real (free ∩ event) ∂π) / (∫ z, (K z).real free ∂π) := by
  have hn : (K ∘ₘ π) free ≠ 0 := by
    intro hz
    simp only [measureReal_def, hz, ENNReal.toReal_zero] at pos
    exact lt_irrefl _ pos
  refine ⟨cond_isProbabilityMeasure hn, ?_⟩
  rw [A640Standards.KernelError.conditional_real _ _ _ hf,
    A617Market.channel_event π K (hf.inter he), A617Market.channel_event π K hf]

/-- Actual encounter-shift frequencies of marked events. Ergodicity is
retained as an additional hold; no limit is inferred from invariance alone.
The quotient counts free events in both numerator and denominator. -/
theorem empirical {μ : Measure Ω} [IsProbabilityMeasure μ]
    {next : Ω → Ω} (hnext : Ergodic next μ) (free event : Set Ω)
    (hf : MeasurableSet free) (he : MeasurableSet event) (pos : 0 < μ.real free) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      birkhoffAverage ℝ next ((free ∩ event).indicator (1 : Ω → ℝ)) n ω /
      birkhoffAverage ℝ next (free.indicator (1 : Ω → ℝ)) n ω)
      atTop (𝓝 (μ.real (free ∩ event) / μ.real free)) := by
  have hb (S : Set Ω) (ω : Ω) : |S.indicator (1 : Ω → ℝ) ω| ≤ 1 := by
    by_cases h : ω ∈ S <;> simp [h]
  have ha := A617Market.ErgodicAverage.bounded_pointwise
    (f := (free ∩ event).indicator (1 : Ω → ℝ)) hnext
    (measurable_const.indicator (hf.inter he)) (by norm_num : (0 : ℝ) ≤ 1)
    (hb (free ∩ event))
  have hw := A617Market.ErgodicAverage.bounded_pointwise
    (f := free.indicator (1 : Ω → ℝ)) hnext
    (measurable_const.indicator hf) (by norm_num : (0 : ℝ) ≤ 1) (hb free)
  filter_upwards [ha, hw] with ω hω hwω
  have hdiv := hω.div hwω (by simpa only [integral_indicator_one hf] using ne_of_gt pos)
  simp only [integral_indicator_one (hf.inter he), integral_indicator_one hf] at hdiv
  change Tendsto (fun n ↦ birkhoffAverage ℝ next ((free ∩ event).indicator (1 : Ω → ℝ)) n ω /
    birkhoffAverage ℝ next (free.indicator (1 : Ω → ℝ)) n ω) atTop _ at hdiv
  exact hdiv

end
end MindFormal.A630GameLearning.Sequential
