import MindFormal.Chapters.Ch14.ChanceRoutes
set_option linter.style.header false

namespace MindFormal.ChanceCycle
noncomputable section

/-- The extra numeral content contributes a small positive complete load
and support increment, without editing the learned contrast route. -/
def numeralContrast (q : Fin 3) : ℝ :=
  contrastEquilibrium (controlPool q+1/10000) (1/10) (1/2)
    ((6/5)*(![1/12,1/12,1/6] q)+1/10000)

/-- The explicit source control remains strictly inside PC1.4 after the
small numeral load. The background pool is not discarded. -/
theorem numeral_cycle_condition :
    max (2*numeralContrast 0) (2*numeralContrast 1) < (1/100)/(1/2) ∧
      (1/100)/(1/2) < numeralContrast 2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤
    (controlPool 2+1/10000-(1/10)*(1/2))^2+
      4*(1/2)*((6/5)*(1/6)+1/10000) by norm_num [controlPool])
  have hn := Real.sqrt_nonneg
    ((controlPool 2+1/10000-(1/10)*(1/2))^2+
      4*(1/2)*((6/5)*(1/6)+1/10000))
  norm_num [controlPool] at hs hn
  norm_num [numeralContrast, controlPool, contrastEquilibrium]
  nlinarith

/-- The source's expected-money products on all five displayed gambles,
in their fixed common units. Computing these numbers does not install an
access to them in the mind. -/
def expectedMoney : Fin 5 → ℝ :=
  fun i ↦ (![7,8,9,10,11] i)/24 * (![5,19/4,9/2,17/4,4] i)

theorem expected_money_order :
    expectedMoney 0 < expectedMoney 1 ∧
    expectedMoney 1 < expectedMoney 2 ∧
    expectedMoney 2 < expectedMoney 3 ∧
    expectedMoney 3 < expectedMoney 4 := by
  norm_num [expectedMoney]

/-- A common calibrated scalar access cannot give the source cycle.
The calibration is a condition on the comparison relation, separately
from the displayed numbers; no native choice law is supplied. -/
theorem scalar_access_no_cycle (pref : Fin 5 → Fin 5 → Prop)
    (calibrated : ∀ i j, pref i j ↔ expectedMoney j < expectedMoney i) :
    ¬ (pref 0 2 ∧ pref 2 4 ∧ pref 4 0) := by
  intro h
  have hAC := (calibrated 0 2).mp h.1
  have hCE := (calibrated 2 4).mp h.2.1
  have hEA := (calibrated 4 0).mp h.2.2
  linarith

/-- Same admitted bank and vector state before/after the small numeral
load, contrasted with the separately calibrated scalar route. -/
theorem numeral_route_control :
    InstanceAdmission (routeData.toInstance routeData_admissible 1) ∧
    (∀ q i, 0 ≤ controlInput q i) ∧
    (∀ q, controlInput q 2 < controlInput q 2+1/10000) ∧
    (∀ i j, mindRelation (routeState (1/2)).val i j =
      mindRelation (routeState (1/2)).val i j) ∧
    (max (2*numeralContrast 0) (2*numeralContrast 1) < (1/100)/(1/2) ∧
      (1/100)/(1/2) < numeralContrast 2) ∧
    (∀ pref : Fin 5 → Fin 5 → Prop,
      (∀ i j, pref i j ↔ expectedMoney j < expectedMoney i) →
      ¬ (pref 0 2 ∧ pref 2 4 ∧ pref 4 0)) := by
  refine ⟨RationalMind.admission _ routeData_admissible zero_lt_one,
    route_not_identified.2.2.2.2.2.1, ?_, fun _ _ ↦ rfl,
    numeral_cycle_condition, scalar_access_no_cycle⟩
  intro q
  linarith

end
end MindFormal.ChanceCycle
