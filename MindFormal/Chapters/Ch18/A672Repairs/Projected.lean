import MindTag
import MindFormal.Run.A672Repairs.ProjectionEnergy
import MindFormal.Chapters.Ch18.A641Awareness.ProjectedMoments

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A672Repairs
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair.CompleteProjection
open scoped NNReal BigOperators

/-- PV20's full stationary projected energy balance. The native finite-source
L2 rows and every bounded radial Itô identity are derived from the displayed
product/QV moments and stationary augmented law. Dominated convergence then
removes the radial cutoff. No entering-state L2, global UI, desired mean or
expectation-limit package is a premise; shared-source covariance is retained. -/
@[clause "23.10" 43]
theorem result_23_10_43_L673
    {Ω A J D : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J] [Fintype D]
    {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (a : A) (Q : D → Fin (N a) → ℝ) (i : Fin (N a)) (H : ℝ≥0)
    (h : ProjectedStationaryHold E a Q i H)
    (lower : ∀ j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ j,(E.normal.range a).upper (.inl (i,j))=none) :
    2*(∫ ω,A641Awareness.projectedLoss E a Q i 0 ω ∂μ)=
      2*(∫ ω,A641Awareness.projectedForce E a Q i 0 ω ∂μ)+
        (∫ ω,A641Awareness.projectedQV E a Q i 0 ω ∂μ) := by
  have hσ (t : ℝ≥0) (ω : Ω) (k : D) (source : J) :
      nativeSigma E a Q i t ω k source = ∑ j,Q k j*(E.observed.member a).amplitude
        (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
          (.inl (i,j)) source := by
    simpa only [nativeSigma,loading,A641Awareness.linearForm_apply,A641Awareness.projectRow,mindRelation] using
      A641Awareness.relationWeights_apply Q i (fun c ↦ (E.observed.member a).amplitude
      (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a) c source) k
  have hq : (fun ω ↦ frobenius (nativeSigma E a Q i 0 ω)) = A641Awareness.projectedQV E a Q i 0 := by
    funext ω
    simp only [frobenius,A641Awareness.projectedQV,hσ]
  have he := projected_energy_balance E a Q i h lower upper
  rw [hq] at he
  exact he

end
end MindFormal.A672Repairs
