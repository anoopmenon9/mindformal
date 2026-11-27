import MindTag
import MindFormal.Example.A640Standards.PreparedRelease
import MindFormal.Tools.A640Standards.PreparationLaw
import MindFormal.Tools.A640Standards.StakesRamp
import MindFormal.Chapters.Ch17.A640Standards.GameLimits

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable Classical.decEq

namespace PreparedRelease

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- SM3.9 is the pushforward of the entering preparation through the
actual first record of a constructed continuing native group. The input
law is a law of seeds, not a law of responses or stochastic generators. -/
@[clause "19.63" 5]
theorem result_native_coupling_19_63_5_L641
    {ε p z : ℝ} (hε : 0 < ε) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hp : ρ.real (Ioi 0) = p) (hz : z ∈ Icc 0 1)
    (Z : Bool → Ω → ℝ) (hZ : ∀ a, StronglyMeasurable[ℱ 0] (Z a))
    (seedLaw : HasLaw (fun ω ↦ (Z false ω, Z true ω)) (PreparedLaw.mixture ρ z) μ)
    (hprep : ∀ᵐ ω ∂μ, ∀ a, |Z a ω| < 1 ∧ Z a ω ≠ 0)
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω,μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∃ (r : PrimitiveGroup.NativeContinuation (group hε Z hZ) hB) (L : r.Regulator),
      (∀ᵐ ω ∂μ,∀ a,(L.observed.records 1 ω a false).val.val 0 =
        (0,Sum.inl (winner (Z a ω)))) ∧
      let response := fun ω a ↦ decide
        (((L.observed.records 1 ω a false).val.val 0).2 = Sum.inl (0 : Fin 4))
      ∀ a b, μ.real {ω | (response ω false,response ω true) = (a,b)} =
        BinaryCoupling.joint p z (a,b) := by
  obtain ⟨r,L,hr⟩ := exists_native_release hε Z hZ hB hnull hprep
  refine ⟨r,L,hr,?_⟩
  dsimp only
  intro a b
  have he : (fun ω ↦ decide
      (((L.observed.records 1 ω false false).val.val 0).2 = Sum.inl (0 : Fin 4))) =ᵐ[μ]
      (fun ω ↦ PreparedLaw.sign (Z false ω)) := by
    filter_upwards [hr] with ω hω
    rw [hω false]
    by_cases h : 0 < Z false ω <;> simp [winner,PreparedLaw.sign,h]
  have he' : (fun ω ↦ decide
      (((L.observed.records 1 ω true false).val.val 0).2 = Sum.inl (0 : Fin 4))) =ᵐ[μ]
      (fun ω ↦ PreparedLaw.sign (Z true ω)) := by
    filter_upwards [hr] with ω hω
    rw [hω true]
    by_cases h : 0 < Z true ω <;> simp [winner,PreparedLaw.sign,h]
  calc
    _ = μ.real {ω | (PreparedLaw.sign (Z false ω),PreparedLaw.sign (Z true ω)) = (a,b)} := by
      apply measureReal_congr
      filter_upwards [he,he'] with ω h h'
      simp only [h,h']
    _ = (PreparedLaw.mixture ρ z).real
        {x | (PreparedLaw.sign x.1,PreparedLaw.sign x.2) = (a,b)} :=
      seedLaw.measureReal_eq (measurableSet_eq_fun
        ((PreparedLaw.sign_measurable.comp measurable_fst).prodMk
          (PreparedLaw.sign_measurable.comp measurable_snd)) measurable_const)
    _ = _ := PreparedLaw.sign_joint ρ hp hz a b

end PreparedRelease

/-- Complete marginals remain fixed while product play is lost at every
positive coupling. A tolerance has its own evaluated outward boundary. -/
@[clause "19.63" 5]
theorem result_coupling_exit_19_63_5_L641 {p : ℝ} (hp : p ∈ Ioo 0 1)
    {z d : ℝ} (hz : 0 ≤ z) :
    (∀ a,MarkError.push (BinaryCoupling.joint p z) Prod.fst a = BinaryCoupling.marginal p a ∧
      MarkError.push (BinaryCoupling.joint p z) Prod.snd a = BinaryCoupling.marginal p a) ∧
    MarkError.tv (BinaryCoupling.joint p z) (BinaryCoupling.independent p) = 2*z*p*(1-p) ∧
    ((∀ s,BinaryCoupling.joint p z s = BinaryCoupling.independent p s) ↔ z = 0) ∧
    (MarkError.tv (BinaryCoupling.joint p z) (BinaryCoupling.independent p) ≤ d ↔
      z ≤ d/(2*p*(1-p))) :=
  ⟨BinaryCoupling.marginals p z,BinaryCoupling.defect ⟨hp.1.le,hp.2.le⟩ hz,
    BinaryCoupling.product_iff hp,BinaryCoupling.tolerance hp hz⟩

/-- SM3's held linear ramp: with positive rate and tolerance and slope
magnitude greater than rate times tolerance, the read started at target p
has the displayed lag at every nonnegative time. Its evaluated positive
logarithmic boundary attains the tolerance; no moving-target law is supplied. -/
@[clause "19.63" 5]
theorem result_stakes_ramp_19_63_5_L641 {ν ε u : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hsmall : ν * ε < |u|) (p : ℝ) :
    (∀ t,0 ≤ t → expConv ν p (fun s ↦ p+u*s) t-(p+u*t) =
      -u/ν*(1-Real.exp (-ν*t))) ∧
    let t := -Real.log (1-ν*ε/|u|)/ν
    0 < t ∧ |-u/ν*(1-Real.exp (-ν*t))| = ε :=
  ⟨fun _ ht ↦ StakesRamp.ramp_error hν ht p u,StakesRamp.ramp_boundary hν hε hsmall⟩

end
end MindFormal.A640Standards
