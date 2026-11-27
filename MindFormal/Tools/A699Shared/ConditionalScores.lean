import MindFormal.Tools.A699Shared.PairedLabels
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
variable {Ω L : Type*} [m₀ : MeasurableSpace Ω] [Fintype L]
  [MeasurableSpace L] [MeasurableSingletonClass L]

def conditionalD (μ : Measure Ω) (m : MeasurableSpace Ω) (A : Set Ω)
    (f g : Ω → L) : ℝ :=
  @historyMean Ω m₀ μ A fun ω ↦ labelD (conditionalLabels μ m f ω) (conditionalLabels μ m g ω)

def conditionalX (μ : Measure Ω) (m : MeasurableSpace Ω) (A : Set Ω)
    (f g : Ω → L) : ℝ :=
  @historyMean Ω m₀ μ A fun ω ↦ labelX (conditionalLabels μ m f ω) (conditionalLabels μ m g ω)

/-- Conditional first-label confidence gives the source's paired
disagreement and excess bounds. The conditional distributions are
computed from the actual measurable records, paired at each known
history, and then averaged over the positive preparation event. -/
theorem conditional_scores_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Set.Iic m₀) {A : Set Ω} (hA : MeasurableSet A) (hpos : 0 < μ.real A)
    (f g : Ω → L) (hf : Measurable f) (hg : Measurable g)
    {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (i j : L)
    (hconf : ∀ᵐ ω ∂μ, ω ∈ A →
      1 - ε ≤ conditionalLabels μ m.1 f ω i ∧ 1 - ε ≤ conditionalLabels μ m.1 g ω j) :
    (i ≠ j → 1-2*ε ≤ conditionalD μ m.1 A f g ∧
      (1-2*ε)^2 ≤ conditionalX μ m.1 A f g) ∧
    (i = j → conditionalD μ m.1 A f g ≤ 2*ε ∧
      conditionalX μ m.1 A f g ≤ 8*ε^2) := by
  apply paired_history_bounds μ hA hpos
    (conditionalLabels_measurable μ m.1 m.2 f)
    (conditionalLabels_measurable μ m.1 m.2 g) _ hε hε2 i j hconf
  filter_upwards [conditionalLabels_isMass μ m.1 m.2 f hf,
    conditionalLabels_isMass μ m.1 m.2 g hg] with ω hω hω'
  exact ⟨hω,hω'⟩

end
end MindFormal.A699Shared
