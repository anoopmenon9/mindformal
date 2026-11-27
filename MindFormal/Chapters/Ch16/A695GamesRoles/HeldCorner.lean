import MindTag
import MindFormal.Run.A695GamesRoles.HeldQuery
import MindFormal.Tools.A695GamesRoles.FourReturns

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- MY1.4--7's named fixed-model, constant-gain, quiet-focus,
scalar-averaged III and held-query conditions. Calibration and all earlier
eligibility/exclusion tests remain precisely the stated premises of the
query implication. The comparison law is the deterministic-start law;
training costs and the first resistant reply are retained. This statement
supplies neither a nonlinear mean formula nor an all-moving witness. -/
@[clause "19.17" 4]
theorem result_19_17_4_L697
    (r : ObservedContinuation μ ℱ A N n V Λ J)
    {P : A630EncounterLaws.ScalarReference} {payoff initial : ℝ}
    (D : ZeroStartComparison μ P payoff initial)
    (hm : ∀ j, Measurable (D.contrast j)) :
    HeldQueryLaw r ∧
    (∀ ν g p J F t, 0 < expConv ν J F t →
      let y := expConv ν (p*J) (fun s ↦ p*F s) t-g
      let z := expConv ν ((1-p)*J) (fun s ↦ (1-p)*F s) t-g
      (y+g)/(y+z+2*g)=p) ∧
    (∀ reward cost safe g υ base y z, y+z+2*g ≠ 0 →
      (base+υ*g*(reward-cost)+υ*(reward*y-cost*z))-
        (base+2*υ*g*safe+υ*safe*(y+z)) =
        υ*(y+z+2*g)*payoffGap reward cost safe ((y+g)/(y+z+2*g))) ∧
    (∀ reward cost safe forecast, 0 < reward+cost →
      (0 < payoffGap reward cost safe forecast ↔ (cost+safe)/(reward+cost) < forecast)) ∧
    (∀ j, HasLaw (D.contrast j) (gaussianReal (D.mean j) (D.variance j)) μ) ∧
    (∀ j, (D.variance j : ℝ) = (contrastNoise P:ℝ)*
      (1-P.rhoMinus (C := Fin 2)^(2*j))/(1-P.rhoMinus (C := Fin 2)^2)) ∧
    (∀ j, D.probability j = if D.variance j = 0 then
      (if 0 < D.mean j then 1 else 0)
      else A617Market.normalCDF (D.mean j/Real.sqrt (D.variance j))) ∧
    (∀ reward cost safe training training' count,
      ((∫ ω, finiteReturn (fun j ↦ {ω | 0 < D.contrast j ω}) reward cost count ω ∂μ)+training)-
        ((count:ℝ)*safe+training') =
        (reward+cost)*(∑ j ∈ Finset.range count,D.probability j)-
          (count:ℝ)*(cost+safe)+training-training') ∧
    (∀ reward cost safe training (count : ℕ), 0 < count → 0 < reward+cost →
      (((count:ℝ)*safe+training <
        (∫ ω, finiteReturn (fun j ↦ {ω | 0 < D.contrast j ω}) reward cost count ω ∂μ)+training) ↔
        (cost+safe)/(reward+cost) <
          (∑ j ∈ Finset.range count,D.probability j)/(count:ℝ))) ∧
    (∀ forecast count,
      (∑ j ∈ Finset.range count, ∫ ω, squaredLoss {ω | 0 < D.contrast j ω} forecast ω ∂μ) =
        (count:ℝ)*forecast^2+(1-2*forecast)*(∑ j ∈ Finset.range count,D.probability j)) ∧
    (∀ (probe : Set Ω), MeasurableSet probe → ∀ hL hC,
      (∫ ω, squaredLoss probe hL ω ∂μ)-(∫ ω, squaredLoss probe hC ω ∂μ) =
        (hL-μ.real probe)^2-(hC-μ.real probe)^2) := by
  refine ⟨held_query_law r,held_prediction_ratio,held_policy_raw_gap,?_,D.law,
    D.variance_formula,D.probability_eq,corner_net_return D hm,
    corner_performance_condition D hm,corner_path_error D hm,?_⟩
  · intro reward cost safe forecast h
    exact payoff_threshold h
  · intro probe hp hL hC
    exact common_probe μ hp hL hC

end
end MindFormal.A695GamesRoles
