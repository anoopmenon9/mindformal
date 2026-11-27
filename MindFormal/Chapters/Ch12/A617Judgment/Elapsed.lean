import MindFormal.Example.A617Judgment.ElapsedProbability
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : Elapsed.Noise → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- 15.12.13; L620. P: the usual original forty-source Brownian ground.
H: no successful trajectory, desired event, numerical act or mean assertion.
C: two signed countercases for elapsed estimation time. Numerical report
labels are fixed at 0 and 1. Within each pair the question, complete physical
entering state and positive neighbouring report links coincide; the carried
first-answer release is .01 versus .5. For z=false, renewed support moves the
actual first answer from number 1 to number 0; for z=true it moves from 0 to 1.
Each native label is certified with failure at most 80 exp(-100); both measured
probability shifts exceed .98. The declared entering preparation is conditional,
with no claim of a separately learned preparation history. The full I-III/D4,
nonconstant surprise gain, vector values with unequal rates, actual IV/V,
unfinished focus and strict-past returned stream continue on original noise.
There is only the activity floor at zero; signed W/v have no physical caps.
The reference is not identified with an expectation. -/
@[clause "15.12" 13]
theorem result_15_12_13_L620
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ z : Bool,
      ∃ r₀ : Elapsed.Native z false hB, ∃ L₀ : r₀.Regulator,
      ∃ r₁ : Elapsed.Native z true hB, ∃ L₁ : r₁.Regulator,
        CountableContinuationRepair.OrdinaryFloor (Elapsed.complete L₀) () ∧
        CountableContinuationRepair.OrdinaryFloor (Elapsed.complete L₁) () ∧
        (∀ᵐ ω ∂μ, r₀.path () 0 ω = Elapsed.start z ∧
          r₁.path () 0 ω = Elapsed.start z) ∧
        (∃ good : Set Ω, MeasurableSet good ∧
          1 - 80 * Real.exp (-100 : ℝ) ≤ μ.real good ∧
          ∀ ω ∈ good, (L₀.observed.records (1 / 2) ω () false).val.val 0 =
            ((1 / 100 : ℝ),Sum.inl (Elapsed.old z))) ∧
        (∃ good : Set Ω, MeasurableSet good ∧
          1 - 80 * Real.exp (-100 : ℝ) ≤ μ.real good ∧
          ∀ ω ∈ good, (L₁.observed.records (1 / 2) ω () false).val.val 0 =
            ((1 / 2 : ℝ),Sum.inl (Elapsed.fresh z))) ∧
        49 / 50 < μ.real (Elapsed.reply L₀ (Elapsed.old z)) -
          μ.real (Elapsed.reply L₁ (Elapsed.old z)) ∧
        49 / 50 < μ.real (Elapsed.reply L₁ (Elapsed.fresh z)) -
          μ.real (Elapsed.reply L₀ (Elapsed.fresh z)) := by
  intro z
  obtain ⟨r₀⟩ := PrimitiveGroup.exists_native_continuation
    (Elapsed.primitive z false) hB hnull
  obtain ⟨L₀⟩ := r₀.exists_regulator hnull
  obtain ⟨r₁⟩ := PrimitiveGroup.exists_native_continuation
    (Elapsed.primitive z true) hB hnull
  obtain ⟨L₁⟩ := r₁.exists_regulator hnull
  refine ⟨r₀,L₀,r₁,L₁,Elapsed.floor L₀,Elapsed.floor L₁,?_,?_,?_,
    Elapsed.signed_probability L₀ L₁⟩
  · filter_upwards [r₀.initial,r₁.initial] with ω h₀ h₁
    exact ⟨h₀ (),h₁ ()⟩
  · obtain ⟨good,hm,hp,he⟩ := (Elapsed.template L₀).event
    change 1 - (Elapsed.noise L₀).failure ≤ μ.real good at hp
    refine ⟨good,hm,?_,fun ω hω ↦ ?_⟩
    · linarith [Elapsed.failure_bound L₀]
    · exact Elapsed.native_answer L₀ (he ω hω)
  · obtain ⟨good,hm,hp,he⟩ := (Elapsed.template L₁).event
    change 1 - (Elapsed.noise L₁).failure ≤ μ.real good at hp
    refine ⟨good,hm,?_,fun ω hω ↦ ?_⟩
    · linarith [Elapsed.failure_bound L₁]
    · exact Elapsed.native_answer L₁ (he ω hω)

end
end MindFormal.A617Judgment
