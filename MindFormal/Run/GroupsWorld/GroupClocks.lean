import MindFormal.Run.GroupsWorld.GroupData
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Native switches of heterogeneous members on their common original
ground. Every switch is selected from the members' actual first-hit records.
The receipt program sees only accepted action histories. -/

namespace MindFormal.GroupsWorld.PrimitiveGroup
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration
attribute [local instance] Classical.propDecidable

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

def clockCap (G : PrimitiveGroup μ ℱ A N n V Λ J) (H : ℝ≥0) : ℕ :=
  (∑ a, (⌊(H : ℝ) / (G.member a).pause false⌋₊ +
    ⌊(H : ℝ) / (G.member a).pause true⌋₊)) + 1

omit [Countable J] [IsProbabilityMeasure μ] in
theorem lt_clockCap (G : PrimitiveGroup μ ℱ A N n V Λ J) (H : ℝ≥0) (a : A) (c : Bool) :
    ⌊(H : ℝ) / (G.member a).pause c⌋₊ < G.clockCap H := by
  have hs := Finset.single_le_sum (fun b (_ : b ∈ Finset.univ) ↦
    Nat.zero_le (⌊(H : ℝ) / (G.member b).pause false⌋₊ +
      ⌊(H : ℝ) / (G.member b).pause true⌋₊)) (Finset.mem_univ a)
  unfold clockCap
  cases c <;> omega

def Stage.records (st : G.Stage hB) (H : ℝ≥0) (ω : Ω) (a : A) : ClockHistories (N a) :=
  carriedProcRecords (G.member a).reads (G.member a).pause (G.admission a).pause_positive
    (G.release a) (st.continuous a) H ω

theorem Stage.hist_known (st : G.Stage hB) (a : A) :
    KnownAt ℱ st.time (emptyClocks (N a)) (fun ω ↦ st.hist ω a) :=
  knownAt_map st.known (measurable_pi_apply a)

def Stage.memberNext (st : G.Stage hB) (H : ℝ≥0) (a : A) : Ω → WithTop ℝ≥0 :=
  carriedStepTime (G.member a).reads (G.member a).pause (G.admission a).pause_positive
    (G.release a) (st.continuous a) H (G.clockCap H) st.time (fun ω ↦ st.hist ω a)

theorem Stage.memberNext_stop (st : G.Stage hB) (H : ℝ≥0) (a : A) :
    IsStoppingTime ℱ (st.memberNext H a) :=
  carriedIsStoppingTime_stepTime _ _ _ (G.release a) (G.release_measurable a)
    (st.adapted a) (st.continuous a) H (G.clockCap H)
    st.stop (st.hist_known a)

def Stage.nextTime (st : G.Stage hB) (H : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ a, st.memberNext H a ω

theorem Stage.nextTime_stop [ℱ.IsRightContinuous] (st : G.Stage hB) (H : ℝ≥0) :
    IsStoppingTime ℱ (st.nextTime H) :=
  IsStoppingTime.iInf (st.memberNext_stop H)

theorem Stage.le_nextTime (st : G.Stage hB) (H : ℝ≥0) (ω : Ω) :
    st.time ω ≤ st.nextTime H ω :=
  le_iInf fun _ ↦ le_max_left _ _

theorem Stage.nextTime_le_member (st : G.Stage hB) (H : ℝ≥0) (ω : Ω) (a : A) :
    st.nextTime H ω ≤ st.memberNext H a ω := iInf_le _ a

def Stage.nextHist (st : G.Stage hB) (H : ℝ≥0) (ω : Ω) : GroupClockHistories A N :=
  fun a c ↦ ⟨censorHistory (st.nextTime H ω) (st.records H ω a c).val,
    censorHistory_chronological _ (st.records H ω a c).property⟩

theorem Stage.nextHist_known [ℱ.IsRightContinuous] (st : G.Stage hB) (H : ℝ≥0) :
    KnownAt ℱ (st.nextTime H) (emptyGroupClocks A N) (st.nextHist H) := by
  intro t
  have hk : ∀ a, Measurable[ℱ t] fun ω ↦
      if st.nextTime H ω ≤ t then st.nextHist H ω a else emptyClocks (N a) := by
    intro a
    exact carriedKnownAt_procRecords (G.member a).reads (G.member a).pause
      (G.admission a).pause_positive (G.release a) (G.release_measurable a)
      (st.adapted a) (st.continuous a) H (st.nextTime_stop H) t
  let : MeasurableSpace Ω := ℱ t
  apply Measurable.of_eval
  intro a
  convert hk a using 1
  funext ω
  split_ifs <;> rfl

def Stage.nextActions (st : G.Stage hB) (H : ℝ≥0) (ω : Ω) : ActionHistories A N :=
  fun a ↦ st.nextHist H ω a false

theorem Stage.nextActions_known [ℱ.IsRightContinuous] (st : G.Stage hB) (H : ℝ≥0) :
    KnownAt ℱ (st.nextTime H) (fun a ↦ emptyClocks (N a) false) (st.nextActions H) :=
  knownAt_map (st.nextHist_known H)
    (Measurable.of_eval fun a ↦ (measurable_pi_apply false).comp (measurable_pi_apply a))

def Stage.nextMode (st : G.Stage hB) (H : ℝ≥0) (t : ℝ≥0) (ω : Ω) : GroupInput A N :=
  fun a ↦ carriedPiecePulse ((G.member a).pause true) (G.pulseRemaining a) (st.nextTime H)
    (fun ω ↦ st.nextHist H ω a) t ω

theorem Stage.nextMode_progressive [ℱ.IsRightContinuous] (st : G.Stage hB) (H : ℝ≥0) :
    Progressive ℱ (st.nextMode H) := by
  intro t
  have hp : ∀ a, StronglyMeasurable[(inferInstance : MeasurableSpace (Iic t)).prod (ℱ t)]
      (fun p : Iic t × Ω ↦ st.nextMode H p.1 p.2 a) := fun a ↦
    carriedPiecePulse_progressive ((G.member a).pause true) (G.pulse_measurable a)
      (st.nextTime_stop H)
      (knownAt_map (st.nextHist_known H) (measurable_pi_apply a)) t
  let : MeasurableSpace Ω := ℱ t
  exact (Measurable.of_eval fun a ↦ (hp a).measurable).stronglyMeasurable

theorem Stage.nextMode_binary (st : G.Stage hB) (H : ℝ≥0) (t : ℝ≥0) (ω : Ω)
    (a : A) (i : Fin (N a)) : st.nextMode H t ω a i ∈ ({0, 1} : Set ℝ) := by
  exact carriedPiecePulse_binary _ _ _ _ t ω i

def Stage.next [ℱ.IsRightContinuous] (st : G.Stage hB) (H : ℝ≥0)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) : G.Stage hB :=
  G.stageOfInputs hB hnull (st.nextTime H) (st.nextTime_stop H)
    (st.nextHist H) (st.nextHist_known H)
    (switchInput (st.nextTime H) st.input (G.world.after (st.nextTime H) (st.nextActions H)))
    (switchInput (st.nextTime H) st.mode (st.nextMode H))
    (progressive_switchInput (st.nextTime_stop H) st.input_progressive
      (G.world.after_progressive (st.nextTime_stop H) _ (st.nextActions_known H)))
    (progressive_switchInput (st.nextTime_stop H) st.mode_progressive
      (st.nextMode_progressive H))
    (locallyBounded_switchInput st.input_locallyBounded (G.world.after_locallyBounded _ _))
    (fun t ω ↦ by
      unfold switchInput
      split_ifs
      · exact G.world.after_nonnegative _ _ _ _
      · exact st.input_nonnegative t ω)
    (fun t ω a i ↦ by
      unfold switchInput
      split_ifs
      · exact st.nextMode_binary H t ω a i
      · exact st.mode_binary t ω a i)

theorem Stage.next_input_of_le [ℱ.IsRightContinuous] (st : G.Stage hB) (H : ℝ≥0)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {t : ℝ≥0} {ω : Ω} (ht : (t : WithTop ℝ≥0) ≤ st.nextTime H ω) :
    (st.next H hnull).input t ω = st.input t ω := switchInput_of_le _ _ _ ht

theorem Stage.next_mode_of_le [ℱ.IsRightContinuous] (st : G.Stage hB) (H : ℝ≥0)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {t : ℝ≥0} {ω : Ω} (ht : (t : WithTop ℝ≥0) ≤ st.nextTime H ω) :
    (st.next H hnull).mode t ω = st.mode t ω := switchInput_of_le _ _ _ ht

theorem Stage.next_agree [ℱ.IsRightContinuous] (st : G.Stage hB) (H : ℝ≥0)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ st.nextTime H ω →
      (st.next H hnull).state a t ω = st.state a t ω := by
  apply ae_all_iff.mpr
  intro a
  exact ((st.next H hnull).response a).eq_of_agree_until (st.response a)
    (progressive_group_apply (st.next H hnull).input_progressive a)
    (progressive_group_apply st.input_progressive a)
    (locallyBounded_group_apply (st.next H hnull).input_locallyBounded a)
    (locallyBounded_group_apply st.input_locallyBounded a) (st.nextTime_stop H) hnull
    (.of_forall fun ω t ht ↦ ⟨congrFun (st.next_input_of_le H hnull ht) a,
      congrFun (st.next_mode_of_le H hnull ht) a⟩)

end
end MindFormal.GroupsWorld.PrimitiveGroup
