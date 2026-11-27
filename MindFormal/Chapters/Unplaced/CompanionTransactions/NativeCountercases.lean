import MindFormal.Run.CompanionTransactions.RejectionWitness
import MindTag

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 17.3.2. Two constructed runs of the same admitted one-content mind
have identical rejection labels at EVERY horizon/slot, yet different actual
activity, trace, signed value and IV clock records. Both retain all writers,
the zero-return causal world and the original positive Brownian loadings. -/
@[clause "17.3" 2]
theorem result_17_3_2 (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω) :
    (RejectionWitness.data false G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
    (RejectionWitness.data true G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
    (∀ H j, (((RejectionWitness.run false G hG ω).native H false).search j).event =
      (((RejectionWitness.run true G hG ω).native H false).search j).event) ∧
    mindActivity ((RejectionWitness.run false G hG ω).realPath 0).val 0 = 0 ∧
    mindActivity ((RejectionWitness.run true G hG ω).realPath 0).val 0 = 2 ∧
    mindTrace ((RejectionWitness.run false G hG ω).realPath 0).val 0 () = 1 ∧
    mindTrace ((RejectionWitness.run true G hG ω).realPath 0).val 0 () = 2 ∧
    mindValue ((RejectionWitness.run false G hG ω).realPath 0).val 0 0 () = 1 ∧
    mindValue ((RejectionWitness.run true G hG ω).realPath 0).val 0 0 () = 2 ∧
    (((RejectionWitness.run false G hG ω).native 0 true).search 0).event ≠
      (((RejectionWitness.run true G hG ω).native 0 true).search 0).event := by
  refine ⟨RejectionWitness.complete false G hG, RejectionWitness.complete true G hG,
    ?_, RejectionWitness.retained_differ G hG ω⟩
  intro H j
  rw [RejectionWitness.rejected, RejectionWitness.rejected]

/-- 17.4.3. Even with zero actual primary delivery, a constructed native
run has full surprise -2 at its initial time. The example's trace-change
and discounted predictions are retained; adding a monetary/truth annotation
to the same zero-input protocol cannot imply zero surprise. -/
@[clause "17.4" 3]
theorem result_17_4_3 (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω) :
    InstanceAdmission (CompanionSocial.HiddenMinds.mind 0) ∧
    (RejectionWitness.data false G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
    (CompanionSocial.HiddenMinds.mind 0).drift.reward (fun _ ↦ 0) = 0 ∧
    assembledResidual (CompanionSocial.HiddenMinds.mind 0).drift (fun _ ↦ 0)
      ((RejectionWitness.run false G hG ω).realPath 0).val () 0 = -2 :=
  ⟨CompanionSocial.HiddenMinds.admission 0, RejectionWitness.complete false G hG,
    RejectionWitness.surprise_zero_time G hG ω⟩

/-- 18.4.3. A native reflected positive-loading run starts on the zero
activity face and stays on its nonnegative side for every realization/time.
Its original activity Brownian loading is 1, as are every W and scalar
value loading. Its actual minimal regulator is monotone and flat off zero;
there is no regulator at an invented tolerance boundary. -/
@[clause "18.4" 3]
theorem result_18_4_3 (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (ω : Ω) :
    InstanceAdmission (CompanionSocial.HiddenMinds.mind 0) ∧
    (RejectionWitness.data false G hG).toPhysicalBrownianData.EvaluatedCompleteRun ∧
    (∀ z i, (CompanionSocial.HiddenMinds.mind 0).amplitude z (.inr (.inl i)) () = 1) ∧
    mindActivity ((RejectionWitness.run false G hG ω).realPath 0).val 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t →
      0 ≤ mindActivity ((RejectionWitness.run false G hG ω).state t) 0) ∧
    ((RejectionWitness.run false G hG ω).push 0 0 = 0 ∧
      Monotone (fun t ↦ (RejectionWitness.run false G hG ω).push t 0) ∧
      ∀ a b : ℝ≥0, a ≤ b →
        (∀ t ∈ Icc a b,
          0 < mindActivity ((RejectionWitness.run false G hG ω).path t).val 0) →
        (RejectionWitness.run false G hG ω).push a 0 =
          (RejectionWitness.run false G hG ω).push b 0) := by
  refine ⟨CompanionSocial.HiddenMinds.admission 0, RejectionWitness.complete false G hG,
    ?_, (RejectionWitness.retained_differ G hG ω).1, ?_,
    physicalGlobal_push_properties _ 0⟩
  · simpa only [Nat.cast_zero, zero_add] using
      (CompanionSocial.HiddenMinds.innovation_bill 0).1
  · intro t ht
    exact (physicalGlobal_coordinate_fields _).2 t ht |>.1 0

end
end MindFormal.CompanionTransactions
