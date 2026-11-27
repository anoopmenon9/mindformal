import MindFormal.Tools.QuantalIdentification
set_option linter.style.header false

namespace MindFormal.FiniteRepresentation
noncomputable section
open Set MeasureTheory

/-- A strict ordering cannot contain the three cyclic comparisons.
A globally fixed tie resolution gives just such a strict ordering. -/
theorem no_triangle {X : Type*} (r : X → X → Prop)
    (trans : ∀ ⦃i j k⦄, r i j → r j k → r i k) (irrefl : ∀ i, ¬ r i i) (a b c : X) :
    ¬ (r b a ∧ r c b ∧ r a c) := by
  rintro ⟨hba,hcb,hac⟩
  exact irrefl a (trans hac (trans hcb hba))

/-- Three measurable events that never occur together have total
probability at most two. This integrates over arbitrary mixtures, not
just a finite mixture of the six strict rankings. -/
theorem triangle_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E F G : Set Ω)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hG : MeasurableSet G)
    (excluded : ∀ ω, ¬ (ω ∈ E ∧ ω ∈ F ∧ ω ∈ G)) :
    μ.real E + μ.real F + μ.real G ≤ 2 := by
  have hpoint (ω : Ω) : E.indicator (fun _ ↦ (1 : ℝ)) ω +
      F.indicator (fun _ ↦ (1 : ℝ)) ω + G.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 2 := by
    classical
    by_cases he : ω ∈ E <;> by_cases hf : ω ∈ F <;> by_cases hg : ω ∈ G
    all_goals first | exact False.elim (excluded ω ⟨he,hf,hg⟩) | norm_num [Set.indicator,he,hf,hg]
  have hiE : Integrable (E.indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
    (integrable_const _).indicator hE
  have hiF : Integrable (F.indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
    (integrable_const _).indicator hF
  have hiG : Integrable (G.indicator (fun _ : Ω ↦ (1 : ℝ))) μ :=
    (integrable_const _).indicator hG
  have h := integral_mono (hiE.add hiF |>.add hiG) (integrable_const (2 : ℝ)) hpoint
  change (∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω + F.indicator (fun _ ↦ (1 : ℝ)) ω +
    G.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) ≤ ∫ _ : Ω, (2 : ℝ) ∂μ at h
  rw [integral_add (f := fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω +
    F.indicator (fun _ ↦ (1 : ℝ)) ω) (g := G.indicator (fun _ ↦ (1 : ℝ)))
    (hiE.add hiF) hiG,integral_add hiE hiF] at h
  simpa [integral_indicator hE,integral_indicator hF,integral_indicator hG,
    setIntegral_const,integral_const] using h

/-- 16.2: fixed-order random utility, with any globally fixed resolution
of ties and arbitrary probability mixing, obeys the triangle ceiling.
The three actual winning events may be proper subsets of the indicated
pairwise comparisons: a deferral can only remove wins. -/
theorem fixed_order_mixture_cycle {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (order : Ω → X → X → Prop)
    (trans : ∀ ω ⦃i j k⦄, order ω i j → order ω j k → order ω i k)
    (irrefl : ∀ ω i, ¬ order ω i i)
    (a b c : X) (winsAB winsBC winsCA : Set Ω)
    (hAB : MeasurableSet winsAB) (hBC : MeasurableSet winsBC) (hCA : MeasurableSet winsCA)
    (AB : ∀ ω ∈ winsAB, order ω b a) (BC : ∀ ω ∈ winsBC, order ω c b)
    (CA : ∀ ω ∈ winsCA, order ω a c) :
    μ.real winsAB + μ.real winsBC + μ.real winsCA ≤ 2 := by
  apply triangle_probability μ winsAB winsBC winsCA hAB hBC hCA
  rintro ω ⟨hab,hbc,hca⟩
  exact no_triangle (order ω) (trans ω) (irrefl ω) a b c
    ⟨AB ω hab,BC ω hbc,CA ω hca⟩

end
end MindFormal.FiniteRepresentation
