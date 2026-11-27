import MindFormal.Example.ContractPresentation.Primitives

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.RedundantPrice
noncomputable section
open Set
open scoped NNReal

abbrev Values := Fin 2 → Unit → ℝ
abbrev Coord := CoordinateIndex (Fin 13) 2 Unit Unit
abbrev horizon := ContractPresentation.horizon
abbrev horizon_pos := ContractPresentation.horizon_pos
abbrev horizon_lt_three := ContractPresentation.horizon_lt_three
abbrev exp_neg_horizon := ContractPresentation.exp_neg_horizon
abbrev gain := ContractPresentation.gain
abbrev gain_bounds := @ContractPresentation.gain_bounds
abbrev gain_regular := ContractPresentation.gain_regular
abbrev gain_mono := @ContractPresentation.gain_mono
abbrev gain_nonconstant := @ContractPresentation.gain_nonconstant
abbrev gain_formula := ContractPresentation.gain_formula
abbrev read := ContractPresentation.read
abbrev read_eq := ContractPresentation.read_eq
abbrev read_lipschitz := ContractPresentation.read_lipschitz
abbrev read_growth := ContractPresentation.read_growth
abbrev read_activity := ContractPresentation.read_activity
abbrev read_value := @ContractPresentation.read_value

end
end MindFormal.RedundantPrice
