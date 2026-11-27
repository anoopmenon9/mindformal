import MindFormal.Chapters.Ch06.SearchWritesRun
import MindFormal.Chapters.Ch06.ViewFlip
import MindFormal.Run.LearningBrownianEvent
import MindFormal.Run.LearningRun
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- SF1 SF9--SF10: a simultaneous quorum on continuous comparison paths;
this event never counts individual hits occurring at different times. -/
def searchQuorum {H : ℝ} (members : Finset (Fin N)) (m : ℕ) (need : ℝ)
    (paths : Fin N → C(HorizonTime H, ℝ)) : Prop :=
  ∃ t, m ≤ (members.filter (fun i ↦ need ≤ paths i t)).card

/-- SF1 SF10: simultaneous quorum probability on the actual constructed
run is sandwiched by its same-innovation lower and upper reflected OU
quorums. fullTargetEnclosure bounds complete targets THROUGHOUT the horizon,
including after individual hits: stopped-at-first-hit enclosures do not
suffice for this claim. No independence is assumed; the Gaussian identity
and sparse-launch basin calculation are separate theorems below. -/
theorem live_SF1 (C : LiveData Ω N n T Λ J 𝒩) (members : Finset (Fin N))
    (m : ℕ) (need : ℝ) (lo hi : Fin N → ℝ)
    (fullTargetEnclosure : ∀ z ∈ C.good, ∀ i ∈ members,
      ∀ t : HorizonTime (C.horizon : ℝ),
      let D := (C.data.toPhysicalNoiseData.globalData z).toFinite C.horizon
      lo i ≤ D.scalarTarget D.coupledHistory i t ∧
        D.scalarTarget D.coupledHistory i t ≤ hi i) :
    C.data.μ.real {z | searchQuorum members m need
      (fun i ↦ actualScalarOU C.data.toPhysicalNoiseData C.horizon i (lo i) z)} -
        C.control.failure ≤ C.data.μ.real {z | searchQuorum members m need
          (fun i ↦ actualScalarPath C.data.toPhysicalNoiseData C.horizon i z)} ∧
    C.data.μ.real {z | searchQuorum members m need
      (fun i ↦ actualScalarPath C.data.toPhysicalNoiseData C.horizon i z)} ≤
      C.data.μ.real {z | searchQuorum members m need
        (fun i ↦ actualScalarOU C.data.toPhysicalNoiseData C.horizon i (hi i) z)} +
          C.control.failure := by
  apply criterion_probability_sandwich C.data.μ C.good _ _ _ (live_good_spec C).2.2
  · rintro z ⟨hz,t,ht⟩
    refine ⟨t,ht.trans (Finset.card_le_card ?_)⟩
    intro i hi'
    simp only [Finset.mem_filter] at hi' ⊢
    refine ⟨hi'.1,hi'.2.trans ?_⟩
    exact (actualScalar_comparison C.data.toPhysicalNoiseData C.horizon i z t
      (fun s _ ↦ fullTargetEnclosure z hz i hi'.1 s)).1
  · rintro z ⟨hz,t,ht⟩
    refine ⟨t,ht.trans (Finset.card_le_card ?_)⟩
    intro i hi'
    simp only [Finset.mem_filter] at hi' ⊢
    refine ⟨hi'.1,hi'.2.trans ?_⟩
    exact (actualScalar_comparison C.data.toPhysicalNoiseData C.horizon i z t
      (fun s _ ↦ fullTargetEnclosure z hz i hi'.1 s)).2

/-- SF1 SF9 exact distribution use: reflectedGaussianDistribution is the
missing identification of the WHOLE constructed reflected comparison path
vector with the proposed Gaussian-grid limit measure. Quorum measurability
is explicit. Only after this distribution equality may the Gaussian measure
be used for the simultaneous event; binomial counts of earlier hits do not
replace it. Independent matched innovations belong to the supplied identity. -/
theorem live_SF1_gaussian (C : LiveData Ω N n T Λ J 𝒩)
    (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (target : Fin N → ℝ)
    (gaussianPathMeasure : Measure (Fin N → C(HorizonTime (C.horizon : ℝ), ℝ)))
    (quorumMeasurable : MeasurableSet {paths : Fin N → C(HorizonTime (C.horizon : ℝ), ℝ) |
      searchQuorum members m need paths})
    (reflectedGaussianDistribution : C.data.μ.map
      (fun z i ↦ actualScalarOU C.data.toPhysicalNoiseData C.horizon i (target i) z) =
        gaussianPathMeasure) :
    C.data.μ.real {z | searchQuorum members m need
      (fun i ↦ actualScalarOU C.data.toPhysicalNoiseData C.horizon i (target i) z)} =
        gaussianPathMeasure.real {paths | searchQuorum members m need paths} := by
  rw [← reflectedGaussianDistribution]
  unfold Measure.real
  rw [Measure.map_apply (Measurable.of_eval (fun i ↦
    actualScalarOU_measurable C.data.toPhysicalNoiseData C.horizon i (target i)))
      quorumMeasurable]
  rfl

/-- SF1 SF4/SF13: an actual trigger followed by protected recruitment needs
the full sparse-basin reference construction, not merely critical rounding.
The source root separation is explicit. sparseBasinReferenceConstruction
is the named missing invariant-region/continuing-writer derivation of the
raised endpoint for every member on triggered good paths. Given that
reference intermediate, the actual completion probability is at least the
actual trigger probability minus the constructed failure. No permanent
stability or unconditional trigger is assumed. -/
theorem live_SF1_recruitment (C : LearningRun Ω N n T Λ J 𝒩)
    (members : Finset (Fin N)) (trigger : Set Ω) (critical : ℕ)
    {need lowerRoot upperRoot finish : ℝ}
    (_hneed : 0 < need) (_hcritical : 2 ≤ critical ∧ critical ≤ members.card)
    (_sparseSeparation : ((critical : ℝ)-1)*need/(members.card : ℝ) < lowerRoot ∧
      lowerRoot < (critical : ℝ)*need/(members.card : ℝ) ∧ need < upperRoot)
    (ht : finish ∈ Icc 0 (C.horizon : ℝ))
    (sparseBasinReferenceConstruction : ∀ z ∈ C.good, z ∈ trigger → ∀ i ∈ members,
      need+C.control.error ≤ C.refCoordinate z (.inr (.inl i)) finish) :
    C.data.μ.real trigger-C.control.failure ≤ C.data.μ.real {z |
      ∀ i ∈ members, need ≤ C.coordinate z (.inr (.inl i)) finish} := by
  apply (criterion_probability_sandwich C.data.μ C.good trigger univ _
    (learningRun_good_spec C).2.2 ?_ (by intro z _; trivial)).1
  rintro z ⟨hz,htr⟩ i hi
  have hd := (abs_le.mp (learningRun_coordinate_distance C z hz (.inr (.inl i)) finish ht)).1
  linarith [sparseBasinReferenceConstruction z hz htr i hi]

end
end MindFormal
