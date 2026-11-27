import MindFormal.Example.A617Judgment.LinkProbability
import MindFormal.Example.A617Judgment.LinkLoss
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : Unit → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 15.12.12; L620. P: original positive Brownian ground and its null completion.
H: no desired path, response, event or acquisition history. C: two signed
countercases for a strengthened positive question-to-report relation, .01
versus 10. Within each pair the question, native clock releases, activities,
traces, values, other links, original noise and full coefficients coincide.
Positive neighbouring numerical links remain present. The labels are the
actual numbers 0 and 1; z reverses their roles. Both actual first-answer
probability shifts exceed .99, with a full F1 enclosure on the same run event.
The preparation is conditional. No learned-history probability is asserted.
All I-III, every value kind, D4, full pool, original positive noises, native
IV/V and causal act returns continue. W/v are signed without physical caps.
The full II coefficient of the stronger relation is negative at entry: its
positive nonconstant gain multiplies a signed loss. No scalar reward replaces
vector delivery, and no expectation is identified with a reference. -/
@[clause "15.12" 12]
theorem result_15_12_12_L620
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ z : Bool,
      ∃ r₀ : LinkStrength.Native z false hB, ∃ L₀ : r₀.Regulator,
      ∃ r₁ : LinkStrength.Native z true hB, ∃ L₁ : r₁.Regulator,
        CountableContinuationRepair.OrdinaryFloor (LinkStrength.complete L₀) () ∧
        CountableContinuationRepair.OrdinaryFloor (LinkStrength.complete L₁) () ∧
        (∀ᵐ ω ∂μ, r₀.path () 0 ω = LinkStrength.start z false ∧
          r₁.path () 0 ω = LinkStrength.start z true) ∧
        (∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
          ∀ ω ∈ good, (LinkStrength.comparison L₀).Certified ω ∧
            (L₀.observed.records (1 / 2) ω () false).val.val 0 =
              ((1 / 2 : ℝ),Sum.inl (LinkStrength.old z))) ∧
        (∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 1000000 ≤ μ.real good ∧
          ∀ ω ∈ good, (LinkStrength.comparison L₁).Certified ω ∧
            (L₁.observed.records (1 / 2) ω () false).val.val 0 =
              ((1 / 2 : ℝ),Sum.inl (LinkStrength.fresh z))) ∧
        99 / 100 < μ.real (LinkStrength.reply L₀ (LinkStrength.old z)) -
          μ.real (LinkStrength.reply L₁ (LinkStrength.old z)) ∧
        99 / 100 < μ.real (LinkStrength.reply L₁ (LinkStrength.fresh z)) -
          μ.real (LinkStrength.reply L₀ (LinkStrength.fresh z)) ∧
        (let d := assembledDrift (LinkStrength.mind z true).drift
          (fun i ↦ (LinkStrength.input z i : ℝ)) 0 (LinkStrength.start z true)
          (.inl (LinkStrength.fresh z,2)); d < 0 ∧ 2 * d < d) := by
  intro z
  obtain ⟨r₀⟩ := PrimitiveGroup.exists_native_continuation
    (LinkStrength.primitive z false) hB hnull
  obtain ⟨L₀⟩ := r₀.exists_regulator hnull
  obtain ⟨r₁⟩ := PrimitiveGroup.exists_native_continuation
    (LinkStrength.primitive z true) hB hnull
  obtain ⟨L₁⟩ := r₁.exists_regulator hnull
  refine ⟨r₀,L₀,r₁,L₁,LinkStrength.floor L₀,LinkStrength.floor L₁,?_,
    LinkStrength.response_event L₀,LinkStrength.response_event L₁,
    (LinkStrength.signed_probability L₀ L₁).1,
    (LinkStrength.signed_probability L₀ L₁).2,LinkStrength.signed_loss z⟩
  filter_upwards [r₀.initial,r₁.initial] with ω h₀ h₁
  exact ⟨h₀ (),h₁ ()⟩

end
end MindFormal.A617Judgment
