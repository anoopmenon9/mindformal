import MindFormal.Run.GroupsWorld.GroupFinite
import MindFormal.Run.GroupsWorld.NativeClockPrefix
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! One causal group switch commutes with restriction to a shorter original
window. The shorter clock has its own proved full-slot cap. -/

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

def Stage.Prefix (S : ℝ≥0) (small big : G.Stage hB) (ω : Ω) : Prop :=
  (∀ t ≤ S, small.input t ω = big.input t ω ∧ small.mode t ω = big.mode t ω) ∧
  small.time ω = cutClock S (big.time ω) ∧
  small.hist ω = fun a ↦ cutClocks S (big.hist ω a)

theorem Stage.records_prefix {small big : G.Stage hB} {S T : ℝ≥0} (hST : S ≤ T)
    {ω : Ω} (hag : ∀ a t, t ≤ S → small.state a t ω = big.state a t ω) (a : A) :
    small.records S ω a = cutClocks S (big.records T ω a) :=
  carriedProcRecords_prefix _ _ _ (G.release a) (small.continuous a)
    (big.continuous a) hST ω (hag a)

theorem Stage.nextTime_prefix {small big : G.Stage hB} {S T : ℝ≥0} (hST : S ≤ T)
    {ω : Ω} (hp : small.Prefix S big ω) (hi : big.Inv T ω)
    (hag : ∀ a t, t ≤ S → small.state a t ω = big.state a t ω) :
    small.nextTime S ω = cutClock S (big.nextTime T ω) := by
  unfold nextTime
  rw [cutClock_iInf]
  apply iInf_congr
  intro a
  have hr := Stage.records_prefix hST hag a
  have hh : small.hist ω a = cutClocks S (big.hist ω a) := congrFun hp.2.2 a
  have hcapS : ∀ c j, SlotFull (((cutClocks S (big.records T ω a)) c).val.val j) →
      j < G.clockCap S := by
    intro c j hf
    rw [← hr] at hf
    exact (carriedPathRecord_full_index _ _ _ (G.release a ω) S.property _ c j hf).trans_lt
      (G.lt_clockCap S a c)
  have hcapT : ∀ c j, SlotFull ((big.records T ω a c).val.val j) → j < G.clockCap T := by
    intro c j hf
    exact (carriedPathRecord_full_index _ _ _ (G.release a ω) T.property _ c j hf).trans_lt
      (G.lt_clockCap T a c)
  change max (small.time ω) (firstNew (G.clockCap S) (small.records S ω a) (small.hist ω a)) =
    cutClock S (max (big.time ω) (firstNew (G.clockCap T) (big.records T ω a) (big.hist ω a)))
  rw [hr, hh, firstNew_cutClocks S _ _ _ _ hcapS hcapT
    (fun c j hf ↦ (hi.1 a c j hf).1), hp.2.1, cutClock_max]

theorem Stage.nextHist_prefix {small big : G.Stage hB} {S T : ℝ≥0} (hST : S ≤ T)
    {ω : Ω} (hθ : small.nextTime S ω = cutClock S (big.nextTime T ω))
    (hag : ∀ a t, t ≤ S → small.state a t ω = big.state a t ω) :
    small.nextHist S ω = fun a ↦ cutClocks S (big.nextHist T ω a) := by
  funext a c
  apply Subtype.ext
  change censorHistory (small.nextTime S ω) (small.records S ω a c).val =
    censorHistory S (censorHistory (big.nextTime T ω) (big.records T ω a c).val)
  have hr := congrArg Subtype.val (congrFun (Stage.records_prefix hST hag a) c)
  rw [hr, hθ]
  exact censorHistory_cutClock S _ _

theorem Stage.next_prefix [ℱ.IsRightContinuous]
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {small big : G.Stage hB} {S T : ℝ≥0} (hST : S ≤ T)
    {ω : Ω} (hp : small.Prefix S big ω) (hi : big.Inv T ω)
    (hag : ∀ a t, t ≤ S → small.state a t ω = big.state a t ω) :
    (small.next S hnull).Prefix S (big.next T hnull) ω := by
  have hθ := Stage.nextTime_prefix hST hp hi hag
  have hh := Stage.nextHist_prefix hST hθ hag
  refine ⟨fun t ht ↦ ?_, hθ, hh⟩
  have hc : small.nextTime S ω < (t : WithTop ℝ≥0) ↔
      big.nextTime T ω < (t : WithTop ℝ≥0) := by
    rw [hθ]
    exact cutClock_lt_iff S _ ht
  by_cases hb : big.nextTime T ω < (t : WithTop ℝ≥0)
  · have hs := hc.mpr hb
    constructor
    · change switchInput (small.nextTime S) small.input
        (G.world.after (small.nextTime S) (small.nextActions S)) t ω =
        switchInput (big.nextTime T) big.input
          (G.world.after (big.nextTime T) (big.nextActions T)) t ω
      unfold switchInput PrimitiveWorld.after
      rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hb, ite_eq_left hb]
      unfold PrimitiveWorld.read Stage.nextActions
      congr 1
      funext a
      have hx := congrArg (fun h ↦ (h a false).val) hh
      rw [hx]
      exact actionPast_censorHistory (big.nextHist T ω a false).property ht
    · change switchInput (small.nextTime S) small.mode (small.nextMode S) t ω =
        switchInput (big.nextTime T) big.mode (big.nextMode T) t ω
      rw [switchInput, ite_eq_left hs, switchInput, ite_eq_left hb]
      funext a
      unfold Stage.nextMode
      rw [carriedPiecePulse_after _ _ _ _ hs, carriedPiecePulse_after _ _ _ _ hb]
      have hx := congrArg (fun h ↦ (h a true).val) hh
      unfold residualPulse
      rw [hx]
      exact congrArg (fun q : Fin (N a) → ℝ ↦ fun i ↦
        max (if (t : ℝ) < G.pulseRemaining a ω i then 1 else 0) (q i))
        (historyPulse_censorHistory (big.nextHist T ω a true).val _ ht)
  · have hs : ¬ small.nextTime S ω < (t : WithTop ℝ≥0) := fun h ↦ hb (hc.mp h)
    constructor
    · exact (small.next_input_of_le S hnull (not_lt.mp hs)).trans
        ((hp.1 t ht).1.trans (big.next_input_of_le T hnull (not_lt.mp hb)).symm)
    · exact (small.next_mode_of_le S hnull (not_lt.mp hs)).trans
        ((hp.1 t ht).2.trans (big.next_mode_of_le T hnull (not_lt.mp hb)).symm)

end
end MindFormal.GroupsWorld.PrimitiveGroup
