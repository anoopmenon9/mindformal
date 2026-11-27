import MindFormal.Chapters.Ch02.OwnNoiseToolkit.FullNative
set_option linter.style.header false

namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {EL EH : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- Full M6 interpretation: one declared projection of the entire bank,
learned benefit/cost calibration, exact cutoffs, the reference floor,
native error allowances and the additional fixed-parameter cost CDF scale. -/
structure IntegratedMonetaryConclusion (P : IntegratedMatchedPair EL EH H)
    (M : MonetaryCalibration P.physical) : Prop where
  source : IntegratedSourceConclusion P
  headroom : ∀ ω, P.family.hG ω = P.family.hN ω + M.cost ω - M.benefit ω
  ratio_tests : ∀ ω,
    (P.family.ratio ω < (P.family.parameters ω).RL ↔ M.cost ω < M.cutoffL ω) ∧
    (P.family.ratio ω < (P.family.parameters ω).RH ↔ M.cost ω < M.cutoffH ω)
  cutoff_difference : ∀ ω,
    M.cutoffL ω - M.cutoffH ω = P.family.hN ω *
      ((P.family.parameters ω).RL - (P.family.parameters ω).RH) ∧
    M.cutoffL ω - M.cutoffH ω = P.family.hN ω *
      ((P.family.parameters ω).g * ((P.family.parameters ω).Q - (P.family.parameters ω).S) *
        ((P.family.parameters ω).PH - (P.family.parameters ω).PL) /
        (((P.family.parameters ω).Q - (P.family.parameters ω).g * (P.family.parameters ω).PL) *
          ((P.family.parameters ω).Q - (P.family.parameters ω).g * (P.family.parameters ω).PH))) ∧
    0 < M.cutoffL ω - M.cutoffH ω
  below_benefit : ∀ ω, M.cutoffL ω < M.benefit ω ∧ M.cutoffH ω < M.benefit ω
  floor_response : ∀ ω, M.benefit ω ≤ M.cost ω →
    ω ∉ P.family.lowYes ∧ ω ∉ P.family.highYes
  floor_rates : (∀ ω, M.benefit ω ≤ M.cost ω) →
    P.pL0 = 0 ∧ P.pH0 = 0 ∧ P.pL ≤ P.zetaL ∧ P.pH ≤ P.zetaH ∧
    P.replyL ≤ P.zetaL / (1 - P.zetaL) ∧ P.replyH ≤ P.zetaH / (1 - P.zetaH)
  cost_cdf : ∀ cL cH : ℝ,
    (∀ ω, M.cutoffL ω = cL) → (∀ ω, M.cutoffH ω = cH) →
    (∀ c, EL.ground.μ.real {ω | M.cost ω = c} = 0) →
    P.pL0 = M.costCDF EL.ground.μ cL ∧ P.pH0 = M.costCDF EL.ground.μ cH ∧
    P.delta0 = M.costCDF EL.ground.μ cL - M.costCDF EL.ground.μ cH ∧
    |P.pL - M.costCDF EL.ground.μ cL| ≤ P.zetaL ∧
    |P.pH - M.costCDF EL.ground.μ cH| ≤ P.zetaH ∧
    |P.replyL - M.costCDF EL.ground.μ cL| ≤ P.zetaL / (1 - P.zetaL) ∧
    |P.replyH - M.costCDF EL.ground.μ cH| ≤ P.zetaH / (1 - P.zetaH)

namespace IntegratedMatchedPair
variable (P : IntegratedMatchedPair EL EH H)

/-- M6's calibration is additional physical read data. Native rates keep
their complete stochastic and boundary error; the cost floor forces only
the held reference rates to zero. The CDF statement uses fixed cutoffs and
null cost atoms, and assumes no measured or fitted cost distribution. -/
theorem monetary_conclusion (M : MonetaryCalibration P.physical)
    (hL : H ≤ EL.horizon) (hH : H ≤ EH.horizon)
    (deadlineL : ∀ ω ∈ P.lowBox.stream, P.lowRead.head ω P.lowRead.stay +
      P.lowRead.error ω P.lowRead.stay < P.lowComparison.reference ω P.lowRead.stay H)
    (deadlineH : ∀ ω ∈ P.highBox.stream, P.highRead.head ω P.highRead.stay +
      P.highRead.error ω P.highRead.stay < P.highComparison.reference ω P.highRead.stay H)
    (lowMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RL})
    (highMeas : MeasurableSet {ω | P.family.ratio ω < (P.family.parameters ω).RH})
    (noLowAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RL} = 0)
    (noHighAtom : EL.ground.μ.real {ω | P.family.ratio ω = (P.family.parameters ω).RH} = 0)
    (zL : P.zetaL < 1) (zH : P.zetaH < 1) : IntegratedMonetaryConclusion P M := by
  have := EL.ground.probability
  have hp := P.population hL hH deadlineL deadlineH lowMeas highMeas
  have pl : |P.replyL - P.pL0| ≤ P.zetaL / (1 - P.zetaL) :=
    reply_correction zL hp.1.2.1 hp.1.2.2
  have ph : |P.replyH - P.pH0| ≤ P.zetaH / (1 - P.zetaH) :=
    reply_correction zH hp.2.2.1 hp.2.2.2
  have law := P.family.probability_gap EL.ground.μ highMeas noLowAtom noHighAtom
  refine {
    source := P.source_conclusion highMeas noLowAtom noHighAtom
    headroom := M.headroom
    ratio_tests := fun ω ↦ ⟨M.ratio_low ω, M.ratio_high ω⟩
    cutoff_difference := fun ω ↦ ?_
    below_benefit := M.cutoffs_below_benefit
    floor_response := M.floor_no_reference
    floor_rates := ?_
    cost_cdf := ?_ }
  · have hd := M.cutoff_difference ω
    exact ⟨hd.1, hd.1.trans (congrArg (fun r ↦ P.family.hN ω * r)
      (P.family.parameters ω).cutoff_difference), hd.2⟩
  · intro hc
    have floor := M.floor_reference_rates EL.ground.μ hc
    have hl0 : P.pL0 = 0 := law.1.symm.trans floor.1
    have hh0 : P.pH0 = 0 := law.2.1.symm.trans floor.2
    refine ⟨hl0, hh0, ?_, ?_, ?_, ?_⟩
    · have h := hp.1.1
      rw [hl0, sub_zero] at h
      exact (le_abs_self _).trans h
    · have h := hp.2.1
      rw [hh0, sub_zero] at h
      exact (le_abs_self _).trans h
    · rw [hl0, sub_zero] at pl
      exact (le_abs_self _).trans pl
    · rw [hh0, sub_zero] at ph
      exact (le_abs_self _).trans ph
  · intro cL cH fixedL fixedH costAtoms
    have hc := M.cdf_comparison EL.ground.μ highMeas noLowAtom noHighAtom
      fixedL fixedH costAtoms
    have hlcdf : P.pL0 = M.costCDF EL.ground.μ cL := law.1.symm.trans hc.1
    have hhcdf : P.pH0 = M.costCDF EL.ground.μ cH := law.2.1.symm.trans hc.2.1
    have hdelta := (P.reference_gap highMeas noHighAtom).symm
    rw [hlcdf, hhcdf] at hdelta
    exact ⟨hlcdf, hhcdf, hdelta, hlcdf ▸ hp.1.1, hhcdf ▸ hp.2.1,
      hlcdf ▸ pl, hhcdf ▸ ph⟩

end IntegratedMatchedPair
end
end MindFormal.MatchedSaving
