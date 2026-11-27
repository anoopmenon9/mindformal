import MindFormal.Example.A617Judgment.References
import MindTag
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section

/-- 15.16.2; L620. P: one admitted mind with two unequal positive value
rates, nonconstant positive gain, positive original noise coefficients and
all self relations. C: two compatible constant, noise-free drift-balance
references have the identical one-case distribution but different balanced
relations and different fixed-unit activity judgments. Every coordinate of
I--III and D4 balances, and neither native clock qualifies, so their zero
mode and constant received input are compatible. The teaching amplitudes
are 53/168 and19/24; case frequencies omit that datum. This is U4's printed
reference scope, with no assertion of a constant noisy sample, stationary
regime, convergence, acquisition or finite noisy response. -/
@[clause "15.16" 2]
theorem result_15_16_2_L620 :
    InstanceAdmission References.mind ∧
    (MeasureTheory.Measure.map (fun _ : Fin 1 → ℝ ↦ ())
      (MeasureTheory.Measure.dirac (fun _ : Fin 1 ↦ (53/168 : ℝ))) =
    MeasureTheory.Measure.map (fun _ : Fin 1 → ℝ ↦ ())
      (MeasureTheory.Measure.dirac (fun _ : Fin 1 ↦ (19/24 : ℝ)))) ∧
    (assembledDrift References.mind.drift (fun _ ↦ 53/168) 0 References.low.val = 0 ∧
    assembledDrift References.mind.drift (fun _ ↦ 19/24) 0 References.high.val = 0) ∧
    ((∀ i, References.mind.reads.guards true References.low i < 0 ∧
      References.mind.reads.guards false References.low i < 0) ∧
     (∀ i, References.mind.reads.guards true References.high i < 0 ∧
      References.mind.reads.guards false References.high i < 0)) ∧
    mindRelation References.low.val 0 0 ≠ mindRelation References.high.val 0 0 ∧
    mindActivity References.low.val 0 ≠ mindActivity References.high.val 0 :=
  ⟨References.admitted, References.same_case_distribution, References.balances,
    References.guards, References.different⟩

end
end MindFormal.A617Judgment
