import MindFormal.Run.GroupEncounter
import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false

namespace MindFormal.Messages
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
open FiniteDecision

/-- MC1.1 for the actually assembled sender/receiver pair. The retained
context instrument includes the declared delivered record; both native timed
act marks, including silence, remain joint. Additive-driver, ordinary-floor,
member sizes may differ; prescribed-record measurability is discharged by
`physical_group_response_measurable` and its native-read companion. -/
theorem message_delivery_kernel_additive_floor_corner
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] {H : ℝ} {N n : Bool → ℕ} {T Λ : Bool → Type*}
    [∀ a, Fintype (T a)] [∀ a, Fintype (Λ a)] (D : Ω → PhysicalGroupData Bool H N n T Λ)
    (prescribedRecordMeasurable : ∀ c, Measurable
      (fun p : Ω × FiniteClocks.Histories (Bool × Bool) (fun c ↦ N c.1) ↦
        nativeActionHistory ((D p.1).flow.schedule p.2 c)))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (enter delivered : Ω → X)
    (he : Measurable enter) (hd : Measurable delivered) (k : ℕ)
    (f : X × ((a : Bool) → ActionSlot (Fin (N a))) → ℝ) (hf : StronglyMeasurable f)
    (hi : Integrable (fun ω ↦ f (GroupEncounter.record D delivered k ω)) μ) :
    μ[fun ω ↦ f (GroupEncounter.record D delivered k ω) |
        MeasurableSpace.comap enter inferInstance] =ᵐ[μ]
      fun ω ↦ ∫ r, f r ∂encounterKernel μ enter
        (GroupEncounter.record D delivered k) (enter ω) :=
  GroupEncounter.conditional_read_additive_floor_corner D prescribedRecordMeasurable
    μ enter delivered he hd k f hf hi

/-- MC1.13's finite strategic corner: a direct device privately simulates
the original message mixture and the same feasible implemented continuation.
All message costs and timing are part of the utility on the outcome record.
The best-reply premise uses the true type's utility for every imitated type. -/
theorem finite_revelation_corner {Θ M O : Type*} [Fintype M] [Fintype O]
    (S : Θ → M → ℝ) (G : M → O → ℝ) (U : Θ → O → ℝ)
    (hS : ∀ θ, Probability (S θ)) (hG : ∀ m, Probability (G m))
    (messageOptimal : ∀ θ, BestReply (S θ) (fun m ↦ mean (G m) (U θ))) :
    let F := fun θ o ↦ ∑ m, S θ m * G m o
    (∀ θ, Probability (F θ)) ∧
      ∀ θ report, mean (F report) (U θ) ≤ mean (F θ) (U θ) := by
  dsimp only
  have expected (θ report : Θ) : mean (fun o ↦ ∑ m, S report m * G m o) (U θ) =
      mean (S report) (fun m ↦ mean (G m) (U θ)) := by
    simp only [mean, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  constructor
  · intro θ
    constructor
    · intro o
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg ((hS θ).1 m) ((hG m).1 o)
    · rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hG _).2, mul_one, (hS θ).2]
  · intro θ report
    rw [expected, expected]
    exact messageOptimal θ (S report) (hS report)

end
end MindFormal.Messages
