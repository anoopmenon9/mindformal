import MindFormal.Run.A876HistoryRepair.ConditionalSeparation
import MindFormal.Run.A876HistoryRepair.CompleteHistory
import MindFormal.Run.A876HistoryRepair.RecordRules

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

def clockPrepared (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) (b : Bool) :=
  clockGroup G hG (fun _ ↦ b) measurable_const

/-- One actual experiment contains both preparations with positive
probability. Preparation is initial world memory; no internal coordinate is
set during the run. Both sensed ports, the primary delivery, own strict-past
action return and continued observation are the declared primitive protocol. -/
def clockMixed (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :=
  clockGroup (clockAfterOne G) (clockAfterOne_complete G hG)
    (clockPastBit G) (clockPastBit_measurable G)

/-- The two native histories meet in the complete physical state, while
their actual first events and their own next releases differ. -/
def NativeMatchedPair (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) : Prop :=
  ∀ᵐ ω ∂G.μ,
    (clockRun G hG (fun _ ↦ false) measurable_const ω).state 1 =
      (clockRun G hG (fun _ ↦ true) measurable_const ω).state 1 ∧
    ∀ c,
      (((clockRun G hG (fun _ ↦ false) measurable_const ω).native 1 c).search 0).event =
        some (7/12,0) ∧
      (((clockRun G hG (fun _ ↦ true) measurable_const ω).native 1 c).search 0).event =
        some (1/2,0) ∧
      ((clockRun G hG (fun _ ↦ false) measurable_const ω).native 1 c).release 1 = 55/12 ∧
      ((clockRun G hG (fun _ ↦ true) measurable_const ω).native 1 c).release 1 = 9/2

theorem native_matched_pair (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G) :
    NativeMatchedPair G hG := by
  filter_upwards [clock_native_full_match G hG (fun _ ↦ false) (fun _ ↦ true)
    measurable_const measurable_const,
    clock_native_first_events G hG (fun _ ↦ false) measurable_const,
    clock_native_first_events G hG (fun _ ↦ true) measurable_const] with ω hs hf ht
  refine ⟨hs,fun c ↦ ?_⟩
  have h0 := hf c
  have h1 := ht c
  norm_num [clockFirst] at h0 h1
  exact ⟨h0.1,h1.1,h0.2,h1.2⟩

/-- These are unequal actual conditional laws on realized complete
histories, distinguished by the specified bounded measurable future read. -/
theorem native_conditional_laws_differ (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ,
      (clockPrepared G hG false).continuationKernel
        ((clockPrepared G hG false).sourceState (fun _ ↦ 1) ω) ≠
      (clockPrepared G hG true).continuationKernel
        ((clockPrepared G hG true).sourceState (fun _ ↦ 1) ω) := by
  filter_upwards [clock_conditional_read G hG false,clock_conditional_read G hG true]
    with ω h0 h1 he
  change (∫ y, clockFutureRead y ∂(clockPrepared G hG false).continuationKernel
    ((clockPrepared G hG false).sourceState (fun _ ↦ 1) ω)) = 0 at h0
  change (∫ y, clockFutureRead y ∂(clockPrepared G hG true).continuationKernel
    ((clockPrepared G hG true).sourceState (fun _ ↦ 1) ω)) = 1 at h1
  rw [he] at h0
  linarith

/-- The entire separation contract, including a single positive-mass
experiment and its sufficient complete-history kernel. All clocks, states,
conditional laws and native identification are conclusions of this family. -/
def RealizedHistorySeparation (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) : Prop :=
  InstanceAdmission clockMind ∧ NativeMatchedPair G hG ∧
  Measurable clockFutureRead ∧
  (∀ b : Bool, ∀ᵐ ω ∂G.μ,
    (∫ y, clockFutureRead y ∂(clockPrepared G hG b).continuationKernel
      ((clockPrepared G hG b).sourceState (fun _ ↦ 1) ω)) = clockBitValue b) ∧
  (∀ᵐ ω ∂G.μ,
    ((clockPrepared G hG false).data.globalData ω).path () 1 =
      ((clockPrepared G hG true).data.globalData ω).path () 1 ∧
    (clockPrepared G hG false).continuationKernel
      ((clockPrepared G hG false).sourceState (fun _ ↦ 1) ω) ≠
    (clockPrepared G hG true).continuationKernel
      ((clockPrepared G hG true).sourceState (fun _ ↦ 1) ω)) ∧
  (G.μ {ω | clockPastBit G ω = true} ≠ 0 ∧ G.μ {ω | clockPastBit G ω = false} ≠ 0) ∧
  (∀ᵐ ω ∂G.μ,
    (∫ y, clockFutureRead y ∂(clockMixed G hG).continuationKernel
      ((clockMixed G hG).sourceState (fun _ ↦ 1) ω)) = clockBitValue (clockPastBit G ω)) ∧
  (¬ ∃ K : Kernel (PhysicalState 2 2 Unit Unit) ClockContinuation,
    ∀ᵐ ω ∂G.μ,
      (clockMixed G hG).continuationKernel ((clockMixed G hG).sourceState (fun _ ↦ 1) ω) =
        K (((clockMixed G hG).data.globalData ω).path () 1)) ∧
  FullHistorySufficient (clockMixed G hG)

/-- The shared native history-separation construction: full physical
matching, calculated clocks, distinct actual conditional future record laws,
positive-mass physical nonfactorization and complete-history sufficiency. -/
theorem realized_history_separation (G : EquationGround Ω (Fin 3))
    (hG : CompletedEquationGround G) : RealizedHistorySeparation G hG := by
  refine ⟨clockMind_admission,native_matched_pair G hG,clockFutureRead_measurable,
    fun b ↦ clock_conditional_read G hG b,?_,clockPastBit_nontrivial G,
    clock_conditional_bit (clockAfterOne G) (clockAfterOne_complete G hG)
      (clockPastBit G) (clockPastBit_measurable G),
    clock_realized_nonfactor G hG,full_history_sufficient (clockMixed G hG)⟩
  filter_upwards [clock_group_full_match G hG (fun _ ↦ false) (fun _ ↦ true)
    measurable_const measurable_const,native_conditional_laws_differ G hG] with ω hs hk
  exact ⟨hs,hk⟩

end
end MindFormal.A876HistoryRepair
