import MindTag
import MindFormal.Tools.A630EncounterLaws.Diagnostics

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- OM2 section 4: a uniform conditional opportunity bound controls
nonvisit of every needed type and their union on the same actual past.
There is no independence requirement for these opportunities. -/
@[clause "19.15" 12]
theorem result_19_15_12_L631 {I : Type*} [Fintype I]
    (visit : I → ℕ → Set Ω) (past : ℕ → MeasurableSpace Ω)
    (sub : ∀ n, past n ≤ mΩ) (hm : ∀ i n, MeasurableSet (visit i n))
    (known : ∀ i n, MeasurableSet[past n] (unvisited (visit i) n))
    {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1)
    (opportunity : ∀ i n, ∀ᵐ ω ∂μ, ω ∈ unvisited (visit i) n →
      z ≤ μ[(visit i n).indicator (1 : Ω → ℝ) | past n] ω) (R : ℕ) :
    μ.real (⋃ i, unvisited (visit i) R) ≤ (Fintype.card I : ℝ)*(1-z)^R :=
  diagnostic_coverage visit past sub hm known hz.le hz1 opportunity R

/-- OM2's midpoint testing specialization: under either separated
hypothesis, N independent binary records with its actual hypothesized
mean have error at most exp(-N gap^2/2). General adaptive records are not
asserted independent; their own testing error remains a separate bill. -/
@[clause "19.15" 13]
theorem result_19_15_13_L631 {N : ℕ} (hN : 0 < N) (X : Fin N → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (binary : ∀ i ω, X i ω=0 ∨ X i ω=1)
    (low high : ℝ) (separated : low < high) :
    ((∀ i, (∫ ω, X i ω ∂μ)=low) →
      μ.real {ω | (low+high)/2 ≤ (∑ i, X i ω)/(N:ℝ)} ≤
        Real.exp (-(N:ℝ)*(high-low)^2/2)) ∧
    ((∀ i, (∫ ω, X i ω ∂μ)=high) →
      μ.real {ω | (∑ i, X i ω)/(N:ℝ) ≤ (low+high)/2} ≤
        Real.exp (-(N:ℝ)*(high-low)^2/2)) := by
  have hr (i : Fin N) (ω : Ω) : X i ω ∈ Icc (0:ℝ) 1 := by
    rcases binary i ω with h|h <;> simp [h]
  have hgap : 0 < high-low := sub_pos.mpr separated
  constructor
  · intro he
    rw [show (low+high)/2=low+(high-low)/2 by ring]
    exact midpoint_upper hN X hm hi hr low he hgap
  · intro he
    rw [show (low+high)/2=high-(high-low)/2 by ring]
    exact midpoint_lower hN X hm hi hr high he hgap

end
end MindFormal.A630EncounterLaws
