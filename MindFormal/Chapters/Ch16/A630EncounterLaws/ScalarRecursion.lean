import MindTag
import MindFormal.Tools.A630EncounterLaws.ScalarMoments

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology NNReal RealInnerProductSpace
attribute [local instance] Classical.decEq Classical.propDecidable

/-- OM1.5, the named averaged reset comparison, on every nonempty finite
menu. Positive primitive acquisition and blank parameters determine the
gain, target and two retention factors. A common/contrast basis is
constructed internally. In that basis the zero-start recursion has its
explicit finite Gaussian distribution, mean and covariance limits,
convergent innovation series and unique invariant distribution; arbitrary
synchronously coupled entering states contract. The displayed physical
operator, finite means, finite covariance and stationary act-coordinate
covariance give the source's original coordinates. The reset balance
retains both trace terms through GN1's filter ratio. This is the named
comparison, with its stated gain/focus/query holds, not an identification
of the full native mean. -/
@[clause "19.13" 14]
theorem result_19_13_14_L631 {C Ω : Type*} [Fintype C] [Nonempty C]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : ScalarReference) (U : C → ℝ) (c₀ : C)
    (Z : ℕ → Ω → EuclideanSpace ℝ C)
    (hZ : ∀ k, HasLaw (Z k) (multivariateGaussian 0 P.Q) μ)
    (independent : iIndepFun Z μ) :
    ∃ b : OrthonormalBasis C ℝ (EuclideanSpace ℝ C), b c₀=uniformVector ∧
      0<P.gain ∧
      ((0<P.rhoPlus (C:=C) ∧ P.rhoPlus (C:=C)<1) ∧
        (0<P.rhoMinus (C:=C) ∧ P.rhoMinus (C:=C)<1)) ∧
      (∀ a d, P.target U a-P.target U d=P.gain*(U a-U d)) ∧
      (∀ a, P.cue/(Fintype.card C:ℝ)*(average U+
          A617Choice.Training.filterF P.reset P.traceRate P.filterRate*(U a-average U))-
        (P.cue^2/(Fintype.card C:ℝ)*
          (average (P.target U).ofLp+
            P.filter*(P.target U a-average (P.target U).ofLp)))/P.horizon=0) ∧
      (∀ x, b.repr.symm (modeScale (P.rho c₀) (b.repr x))=
        P.rhoPlus (C:=C) • commonProject x+P.rhoMinus (C:=C) • (x-commonProject x)) ∧
      RetainedGaussian (P.rho c₀) (b.repr (P.target U)) P.Q Z μ ∧
      (∀ n a, (∫ x,modeRead (fun i ↦ b i a) x ∂multivariateGaussian
        (b.repr (P.target U)-modeScale (fun i ↦ P.rho c₀ i^n) (b.repr (P.target U)))
        (∑ k ∈ Finset.range n,covarianceTerm (P.rho c₀) P.Q k))=
        P.target U a-(P.rhoPlus (C:=C)^n*average (P.target U).ofLp+
          P.rhoMinus (C:=C)^n*(P.target U a-average (P.target U).ofLp))) ∧
      (∀ n, (∑ k ∈ Finset.range n,covarianceTerm (P.rho c₀) P.Q k)=
        diagonal (scalarRetention c₀
          (P.blank^2*(1-(P.rhoPlus (C:=C)^2)^n)/(1-P.rhoPlus (C:=C)^2))
          (P.blank^2*(1-(P.rhoMinus (C:=C)^2)^n)/(1-P.rhoMinus (C:=C)^2)))) ∧
      (∀ a d, cov[modeRead (fun i ↦ b i a),modeRead (fun i ↦ b i d);
        multivariateGaussian (b.repr (P.target U)) (retainedCov (P.rho c₀) P.Q)]=
        P.blank^2/(1-P.rhoMinus (C:=C)^2)*(if a=d then 1 else 0)+
          (P.blank^2/(1-P.rhoPlus (C:=C)^2)-P.blank^2/(1-P.rhoMinus (C:=C)^2))/
            (Fintype.card C:ℝ)) := by
  obtain ⟨b,hb⟩ := scalar_basis_exists c₀
  refine ⟨b,hb,P.gain_positive,P.retentions,P.target_contrast U,?_,?_,
    retained_gaussian (P.rho_nonnegative c₀) (P.rho_lt_one c₀) _ P.Q_positive Z hZ independent,
    ?_,scalar_finite_covariance P c₀,?_⟩
  · exact acquisitionTarget_balance P.reset_nonnegative P.traceRate_positive
      P.filterRate_positive P.horizon_positive P.cue_positive U
  · exact scalar_retention_physical b c₀ hb _ _
  · exact fun n a ↦ scalar_physical_mean P c₀ b hb U n a _
  · exact scalar_stationary_covariance b c₀ hb P.retentions.1.1.le P.retentions.1.2
      P.retentions.2.1.le P.retentions.2.2 (sq_nonneg P.blank) _

end
end MindFormal.A630EncounterLaws
