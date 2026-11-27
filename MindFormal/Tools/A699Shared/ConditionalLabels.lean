import MindFormal.Tools.A699Shared.PastConfidence
import MindFormal.Tools.A699Shared.LabelBounds
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {Ω L : Type*} {m₀ : MeasurableSpace Ω} [Fintype L]
  [MeasurableSpace L] [MeasurableSingletonClass L]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

def conditionalLabels (m : MeasurableSpace Ω) (f : Ω → L) (ω : Ω) (i : L) : ℝ :=
  conditionalProbability μ m {z | f z = i} ω

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [IsProbabilityMeasure μ] in
theorem conditionalLabels_measurable (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (f : Ω → L) (i : L) :
    Measurable[m₀] (fun ω ↦ conditionalLabels μ m f ω i) :=
  (stronglyMeasurable_condExp.mono hm).measurable

/-- Conditional first-label masses, including a missing label, form a
probability vector on almost every complete preparation history. -/
theorem conditionalLabels_isMass (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (f : Ω → L) (hf : Measurable[m₀] f) :
    ∀ᵐ ω ∂μ, IsLabelMass (conditionalLabels μ m f ω) := by
  classical
  let a := fun i : L ↦ {z | f z = i}.indicator (fun _ ↦ (1 : ℝ))
  have ha : ∀ i, @MeasurableSet Ω m₀ {z | f z = i} :=
    fun i ↦ hf (measurableSet_singleton i)
  have hi : ∀ i ∈ Finset.univ, Integrable (a i) μ :=
    fun i _ ↦ (integrable_const _).indicator (ha i)
  have hsum : ∑ i, a i = fun _ ↦ (1 : ℝ) := by
    funext ω
    simp [a,indicator,Finset.mem_univ]
  have hc := condExp_finsetSum hi m
  rw [hsum,condExp_const hm] at hc
  have hb : ∀ᵐ ω ∂μ, ∀ i, conditionalLabels μ m f ω i ∈ Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ conditionalProbability_bounds μ m {z | f z = i}
  filter_upwards [hc,hb] with ω hω hω'
  refine ⟨fun i ↦ (hω' i).1,?_⟩
  simpa only [conditionalLabels,conditionalProbability,a,Finset.sum_apply] using hω.symm

end
end MindFormal.A699Shared
