import MindFormal.Example.A595Carried.ActiveCohort

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.Active
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) {ε : ℝ} (hε : 0<ε) (θ : ℝ)

/-- Every actual target act changes the strict-past received cue and
primary delivery. At the event itself the entering input is retained. -/
theorem causal_return : ∀ᵐ z ∂B.μ,∀ s,
    ((((experiment B hB ε θ hε).supportHistory z).native horizon false).search 0).event=
      some (s,1) → ∀ t∈Ioc s (horizon:ℝ),
        ((experiment B hB ε θ hε).supportHistory z).input t=after := by
  classical
  filter_upwards [physicalBrownian_good_ae (experiment B hB ε θ hε).own.data.toPhysicalNoiseData]
    with z hz s hs t ht
  let G := (experiment B hB ε θ hε).supportHistory z
  have hsG : ((G.native horizon false).search 0).event=some (s,1) := hs
  have ha := ((G.native horizon false).search 0).attained s 1 hs
  have hs0 : 0≤ s := by simpa only [(G.native horizon false).initial_release] using ha.1
  have ht0 := hs0.trans ht.1.le
  rw [physicalGlobal_input_eq G horizon t ⟨ht0,ht.2⟩]
  change (if (experiment B hB ε θ hε).own.data.toPhysicalNoiseData.Good z then
    returned (actionPast (max t 0) ((G.toFinite horizon).coupledHistory false).val) else 0)=after
  rw [ite_eq_left hz,max_eq_left ht0,finite_history_native]
  simp [returned,actionPast,nativeActionHistory,hsG,ht.1]

theorem cohort_nontrivial : 0<cohortProbability B hB ∧ cohortProbability B hB<1 := by
  have h := abs_lt.mp (cohort_certificate B hB)
  have hb := reference_average_decimal
  constructor <;> linarith [h.1,h.2,hb.1,hb.2]

end
end MindFormal.A595Carried.Active
