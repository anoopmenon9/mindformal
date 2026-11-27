import MindFormal.Example.CompanionExchange.SupportAndReturn
import MindFormal.Example.CompanionExchange.Settlement
import MindFormal.Tools.CompanionExchange.Welfare

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ReceiptTiming
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {K : Fin 2 → ℝ} {hε : 0 < epsilon} {hε1 : epsilon ≤ 1}
  {hK : ∀ j, K j ∈ Icc (0 : ℝ) 1}
  {B : PairSource → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {r : PrimitiveGroup.NativeContinuation (exchangeGroup hε hε1 hK) hB}

def judgments (L : r.Regulator) (ω : Ω) (t : ℝ) (j : Fin 2) (s : Bool) : ℝ :=
  output ((completeExchange L).observed.path j t.toNNReal ω) (if s then a else b)

def endpointGap (L : r.Regulator) (ω : Ω) (j : Fin 2) : ℝ :=
  judgments L ω 10 j true - judgments L ω 10 j false

def actualHolding (L : r.Regulator) (ω : Ω) (t : ℝ) : Bool :=
  allocation (fun j ↦ actionPast t ((completeExchange L).observed.records 11 ω j false).val)

/-- The comparison at time 10 is prospective, with the past trial already
fixed. The strict-past holding at 10 precedes the return act at that time. -/
structure CommonOutcome (L : r.Regulator) (ω : Ω) : Prop where
  initial : ∀ j c, ((completeExchange L).observed.records 11 ω j c).val.val 0 =
    (0, Sum.inl a)
  focus : ∀ j k, k ≤ 10 → ((completeExchange L).observed.records 11 ω j true).val.val k =
    ((k : ℝ), Sum.inl a)
  release : ∀ j, (completeExchange L).observed.nativeRelease 11 ω j false 1 = 10
  trial : ∀ t ∈ Ioc 0 (10 : ℝ), actualHolding L ω t = true
  entering_support : SupportsAllocation (judgments L ω 0) true (fun _ ↦ 1)

structure ReturnOutcome (L : r.Regulator) (ω : Ω) : Prop extends CommonOutcome L ω where
  comparison : ∀ j, 1/2 < judgments L ω 10 j false - judgments L ω 10 j true
  threshold : ∀ j, (985/1000 : ℝ) < judgments L ω 10 j false ∧
    judgments L ω 10 j true < (475/1000 : ℝ)
  next : ∀ j, ((completeExchange L).observed.records 11 ω j false).val.val 1 =
    (10, Sum.inl b)
  returned : ∀ t ∈ Ioc 10 (11 : ℝ), actualHolding L ω t = false
  pareto : StrictParetoDominates (judgments L ω 10) false true
  no_prices : ¬∃ price : Fin 2 → ℝ, SupportsAllocation (judgments L ω 10) true price

structure RetainOutcome (L : r.Regulator) (ω : Ω) : Prop extends CommonOutcome L ω where
  threshold : ∀ j, (1960/1000 : ℝ) < judgments L ω 10 j true ∧
    judgments L ω 10 j false < (1015/1000 : ℝ)
  next : ∀ j, ((completeExchange L).observed.records 11 ω j false).val.val 1 =
    (10, Sum.inl a)
  retained : ∀ t ∈ Ioc 10 (11 : ℝ), actualHolding L ω t = true

variable {L : r.Regulator} {ω : Ω} (P : ∀ j, NativeSample L ω j)

theorem judgments_sample (t : ℝ) (j : Fin 2) (s : Bool) :
    judgments L ω t j s = output ((trialPath P j).state t) (if s then a else b) := by
  unfold judgments
  rw [← (P j).state t]
  rfl

theorem common_outcome (T : ∀ j, SharpTube (trialPath P j)) : CommonOutcome L ω where
  initial j := (P j).initial_act
  focus j := focus_records P j (T j)
  release j := (P j).test_release
  trial t ht := trial_allocation P ht
  entering_support := by
    apply initial_equal_prices
    intro j
    rw [judgments_sample P 0 j false, judgments_sample P 0 j true]
    change output ((P j).sharp.state 0) b < output ((P j).sharp.state 0) a
    rw [(P j).initial, entering_output, entering_output]
    norm_num [a, b]

theorem return_outcome (T : ∀ j, SharpTube (trialPath P j))
    (hlo : ∀ j, K j = 1 / 25) : ReturnOutcome L ω := by
  have hm j := (T j).low_at (hlo j)
  have hcomp : ∀ j, 1/2 < judgments L ω 10 j false - judgments L ω 10 j true := by
    intro j
    rw [judgments_sample P 10 j false, judgments_sample P 10 j true]
    exact (hm j).1
  have hstrict : ∀ j, judgments L ω 10 j true < judgments L ω 10 j false := by
    intro j
    linarith [hcomp j]
  have hn j := next_return P j (T j) (hlo j)
  refine ⟨common_outcome P T, hcomp, ?_, hn, ?_, endpoint_pareto _ hstrict,
    endpoint_no_support _ hstrict⟩
  · intro j
    rw [judgments_sample P 10 j false, judgments_sample P 10 j true]
    exact (hm j).2
  · intro t ht
    change allocation (fun j ↦ actionPast t (r.records 11 ω j false).val) = false
    simpa [a, b] using allocation_after_test P (fun _ ↦ b) hn ht

theorem retain_outcome (T : ∀ j, SharpTube (trialPath P j))
    (hhi : ∀ j, K j = 4 / 5) : RetainOutcome L ω := by
  have hn j := next_retain P j (T j) (hhi j)
  refine ⟨common_outcome P T, ?_, hn, ?_⟩
  · intro j
    rw [judgments_sample P 10 j true, judgments_sample P 10 j false]
    exact (T j).high_at (hhi j)
  · intro t ht
    change allocation (fun j ↦ actionPast t (r.records 11 ω j false).val) = true
    simpa only [and_self, ite_true] using allocation_after_test P (fun _ ↦ a) hn ht

end
end MindFormal.CompanionExchange
