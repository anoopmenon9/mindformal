import MindFormal.Tools.A695GamesRoles.ZeroStart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {P : A630EncounterLaws.ScalarReference} {gap initial : ℝ}
  (D : ZeroStartComparison μ P gap initial)
  (hm : ∀ j, Measurable (D.contrast j))

include hm in
/-- All finite primary-return and training components, in the same
units in the two arms. Training is retained explicitly, and cancels only
under the printed matched-total assumption. -/
theorem corner_net_return (reward cost safe training training' : ℝ) (N : ℕ) :
    ((∫ ω, finiteReturn (fun j ↦ {ω | 0 < D.contrast j ω}) reward cost N ω ∂μ)+training)-
      ((N:ℝ)*safe+training') =
    (reward+cost)*(∑ j ∈ Finset.range N, D.probability j)-(N:ℝ)*(cost+safe)+training-training' := by
  rw [finiteReturn_integral μ (fun j ↦ {ω | 0 < D.contrast j ω}) (fun j ↦ (hm j) (measurableSet_Ioi (a := (0:ℝ)))) reward cost N]
  change (reward+cost)*(∑ j ∈ Finset.range N,D.probability j)-(N:ℝ)*cost+training-
      ((N:ℝ)*safe+training') = _
  ring

include hm in
/-- With matched training, the net advantage is positive exactly when
the mean free-reply probability exceeds the declared payoff threshold. -/
theorem corner_performance_condition (reward cost safe training : ℝ) (N : ℕ)
    (hN : 0 < N) (hpay : 0 < reward+cost) :
    ((N:ℝ)*safe+training <
      (∫ ω, finiteReturn (fun j ↦ {ω | 0 < D.contrast j ω}) reward cost N ω ∂μ)+training) ↔
      (cost+safe)/(reward+cost) <
        (∑ j ∈ Finset.range N, D.probability j)/(N:ℝ) := by
  have he := corner_net_return D hm reward cost safe training training N
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_lt_div_iff₀ hpay hn]
  constructor <;> intro h <;> nlinarith

include hm in
/-- The same sign read determines both the encountered-path score and
return. No independent replay, stationary preparation or missing first
costly encounter is substituted. -/
theorem corner_path_error (forecast : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, ∫ ω, squaredLoss {ω | 0 < D.contrast j ω} forecast ω ∂μ) =
      (N:ℝ)*forecast^2+(1-2*forecast)*(∑ j ∈ Finset.range N,D.probability j) := by
  have h (j : ℕ) := squaredLoss_integral μ (event := {ω | 0 < D.contrast j ω})
    ((hm j) (measurableSet_Ioi (a := (0:ℝ)))) forecast
  calc
    _ = ∑ j ∈ Finset.range N,
        (forecast^2+(1-2*forecast)*D.probability j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [h j]
      dsimp [ZeroStartComparison.probability]
      ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp

end
end MindFormal.A695GamesRoles
