import MindTag
import MindFormal.Example.A617Market.GaussianReference

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section
open MeasureTheory ProbabilityTheory MarketComparisonMath
open scoped NNReal BigOperators

/-- 18.11.29, L618. P: MN1's fixed-calendar, constant-gain, quiet-focus,
scalar Gaussian query reference, with the learned good/redemption target,
both contraction modes, positive redemption utility, and independent fixed
pair/price opportunities. H: the declared reference branch uses independent
trader innovations, and positive accepted mass; actual finite native use
requires the complete enclosure of 18.11.33, rather than conditioning a
Gaussian query on prior qualification. C: integrating the actual independent
Gaussian contrast regions gives PM1.7's sum of seller/buyer CDF products,
normalized by the sum over prices. Contrast variance and both mode invariant
laws are derived, with money noise scale sqrt(2) sigma/(c M sqrt(1-eMinus²)).
No unlimited Gaussian settling is asserted for an interacting native run. -/
@[clause "18.11" 29]
theorem result_18_11_29_L618 {P K : Type*} [Fintype P] [Fintype K]
    (seller buyer : P → CalendarTrader) (grid : K → ℝ) (rho : P → K → ℝ)
    (ha : 0 < ∑ k, calendarMass seller buyer grid rho k) :
    (∀ a k, (calendarPairLaw (seller a) (buyer a) (grid k)).real
      {z | 0 < z.1 ∧ 0 < z.2}=
        normalCDF ((grid k-(seller a).cutoff)/(seller a).scale)*
          normalCDF (((buyer a).cutoff-grid k)/(buyer a).scale)) ∧
    (∀ k, acceptedProbability (calendarMass seller buyer grid rho) k=
      (∑ a, rho a k*normalCDF ((grid k-(seller a).cutoff)/(seller a).scale)*
        normalCDF (((buyer a).cutoff-grid k)/(buyer a).scale))/
      (∑ j, ∑ a, rho a j*normalCDF ((grid j-(seller a).cutoff)/(seller a).scale)*
        normalCDF (((buyer a).cutoff-grid j)/(buyer a).scale))) ∧
    (∑ k, acceptedProbability (calendarMass seller buyer grid rho) k)=1 := by
  refine ⟨fun a k ↦ calendar_pair_acceptance _ _ _,fun k ↦ ?_,accepted_normalization _ ha⟩
  simp only [acceptedProbability,calendar_mass_formula]

end
end MindFormal.A617Market
