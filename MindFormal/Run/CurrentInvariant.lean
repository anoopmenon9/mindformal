import MindFormal.Tools.FellerInvariant
import MindFormal.Run.AdmittedCurrentSegment
set_option linter.style.header false
set_option synthInstance.maxSize 256

/-! A proved existence criterion on the computed native segment kernel.
The entry's Feller/tightness holds are explicit; neither an invariant law
nor identification with the original encounter chain is supplied. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction NNReal

variable {A : Type*} [Fintype A] [Nonempty A] {H : ℝ} {N n : A → ℕ}
  {T Λ : A → Type*} [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)]
  {Memory Source : Type*} [MeasurableSpace Memory] [MeasurableSpace Source]
  [MetricSpace Memory] [SecondCountableTopology Memory] [BorelSpace Memory]

/-- OM1's Feller/tight-average branch constructs an invariant probability
for the actual segment update on the exact current-coordinate space. The
kernel and its iterates are computed by the residual solver, not data.
This does not assert the unresolved original-encounter identification. -/
theorem CurrentSegmentProgram.exists_invariant
    (P : CurrentSegmentProgram A H N n T Λ Memory Source)
    (ν : Measure Source) [IsProbabilityMeasure ν] (μ : ProbabilityMeasure P.State)
    (feller : ∀ f : P.State →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂P.kernel ν x))
    (tight : IsTightMeasureSet {η : Measure P.State |
      ∃ k, η = (FellerInvariant.average (P.kernel ν) μ k : Measure P.State)}) :
    ∃ π : ProbabilityMeasure P.State, P.Invariant ν π :=
  FellerInvariant.exists_invariant (P.kernel ν) μ
    (FellerInvariant.continuous_step _ feller) tight

/-- The admitted heterogeneous family's own coefficient/source adapter
satisfies the same existence criterion. The memory space has its declared
separable metric Borel structure. Feller and tightness are the entry's
holds on this computed transition, not an invariant-probability premise. -/
theorem admitted_current_segment_invariant
    {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
    (E : AdmittedGroup Ω A N n T Λ J)
    [MetricSpace E.world.Memory] [SecondCountableTopology E.world.Memory]
    [BorelSpace E.world.Memory] (H : ℝ≥0)
    (advance : (E.world.Memory × (J ⊕ E.world.Private → C(ℝ≥0, ℝ))) ×
      FiniteClocks.Histories (A × Bool) (fun c ↦ N c.1) → E.world.Memory)
    (ha : Measurable advance)
    (μ : ProbabilityMeasure (E.currentSegment H advance ha).State)
    (feller : ∀ f : (E.currentSegment H advance ha).State →ᵇ ℝ,
      Continuous (fun x ↦ ∫ y, f y ∂(E.currentSegment H advance ha).kernel E.freshLaw x))
    (tight : IsTightMeasureSet {η : Measure (E.currentSegment H advance ha).State |
      ∃ k, η = (FellerInvariant.average ((E.currentSegment H advance ha).kernel E.freshLaw)
        μ k : Measure (E.currentSegment H advance ha).State)}) :
    ∃ π : ProbabilityMeasure (E.currentSegment H advance ha).State,
      (E.currentSegment H advance ha).Invariant E.freshLaw π :=
  (E.currentSegment H advance ha).exists_invariant E.freshLaw μ feller tight

end
end MindFormal
