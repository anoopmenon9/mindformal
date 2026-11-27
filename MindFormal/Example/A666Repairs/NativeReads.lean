import MindFormal.Example.A666Repairs.NativeValidity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice A641Practice.Symmetric
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem observed_some (ev : Option (ℝ × Fin 6)) (t : ℝ) (i : Fin 6) :
    observedSlot ev=(t,Sum.inl i) ↔ ev=some (t,i) := by
  cases ev <;> simp [observedSlot,emptyActionSlot,Prod.ext_iff]

variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (noise : ℝ) (hn : 0 < noise) (changed first : Bool) (H : ℝ≥0)
local notation "E" => experiment B hB noise hn changed H
local notation "P" => nativePreparation B hB noise hn changed first H

theorem native_slot (ω : Ω) (K : ℝ≥0) (c : Bool) (k : ℕ) (t : ℝ) (i : Fin 6) :
    (P).slot ω K c k=(t,Sum.inl i) ↔
      (E).supportRecord K c k ω=(t,Sum.inl (encoding first i)) := by
  rw [StateExperiment.support_record_event_iff]
  change observedSlot (semanticEvent first _)=_ ↔ _
  rw [observed_some]
  exact transported_event _ _ _ _

/-- A single fixed physical instrument is used on each constructed
native experiment. The code instruments appear only in this proved
transport identity, not in the public pair's physical reads. -/
theorem native_answered :
    (P).answered semanticProbe (1/10) (duration/100) horizon=
      Readiness.answeredFrom (E) (codedProbe first) (1/10) (duration/100) (fun _ ↦ 0) horizon := by
  ext ω
  change (∃ t∈Icc (0:ℝ) (horizon:ℝ), ∃ q∈semanticProbe,
    (1/10+duration/100:ℝ) ≤ mindActivity ((P).state ω t) q.1 ∧
    (1/10+duration/100:ℝ) ≤ mindActivity ((P).state ω t) q.2.1 ∧
    ∃ k, (P).slot ω horizon false k=(t,Sum.inl q.2.2)) ↔ _
  simp only [semanticProbe,Finset.mem_singleton]
  simp_rw [native_slot]
  cases first <;>
    simp [Readiness.answeredFrom,Readiness.answerRead,codedProbe,semanticProbe,
      nativePreparation,NativeD13.state,semanticState,Relabel.activity,encoding,
      exchange,Equiv.swap_apply_def]
  all_goals rfl

theorem native_understood :
    (P).understood semanticProbe (1/10) (duration/100) horizon=
      Readiness.understoodFrom (E) (codedProbe first) (1/10) (duration/100) (fun _ ↦ 0) horizon := by
  cases first <;> ext ω <;>
    simp [NativeD13.understood,Readiness.understoodFrom,Readiness.understandingRead,
      codedProbe,semanticProbe,nativePreparation,NativeD13.state,semanticState,
      Relabel.activity,encoding,exchange,Equiv.swap_apply_def]
  all_goals rfl

theorem native_baseline (K : ℝ≥0) (ω : Ω) :
    (P).baselineAt K ω=baselineRecord ((E).supportHistory ω) K first := rfl

/-- Exact equality of the two actual physical observation records at
all horizons and all draws, including outside every enclosure event. -/
theorem physical_baseline_equal (K : ℝ≥0) (ω : Ω) :
    (nativePreparation B hB noise hn false true H).baselineAt K ω=
      (nativePreparation B hB noise hn false false H).baselineAt K ω :=
  exact_baseline_record _ (noise:=noise) rfl K

theorem physical_law_equal (K : ℝ≥0) :
    (nativePreparation B hB noise hn false true H).baselineLaw K=
      (nativePreparation B hB noise hn false false H).baselineLaw K := by
  unfold NativeD13.baselineLaw
  congr 1
  funext ω
  exact physical_baseline_equal B hB noise hn H K ω

/-- Strict-past actual-action input returns survive the physical swap.
The native action mask has just the fixed physical output 3, so the
entire action history, including failures, has identical physical labels. -/
theorem native_returns (ω : Ω)
    (hg : (E).own.data.toPhysicalNoiseData.Good ω) {t : ℝ} (ht : t∈Icc (0:ℝ) H) :
    ∃ h : FiniteActionHistory (Fin 6),
      (∀ k, h.val k=(P).slot ω H false k) ∧ ChronologicalHistory h ∧
      (P).input ω t=returned changed (t,actionPast t h) := by
  let G := (E).supportHistory ω
  have hslot (k : ℕ) : (P).slot ω H false k=
      (nativeActionHistory (G.native H false)).val k := by
    cases first
    · have he := action_record_transport G (noise:=noise) rfl H k
      change observedSlot (semanticEvent false _)=_
      rw [← he]
      cases hv : ((G.native H false).search k).event <;>
        simp [semanticEvent,encoding,observedSlot,nativeActionHistory,hv]
    · change observedSlot (semanticEvent true _)=_
      cases hv : ((G.native H false).search k).event <;>
        simp [semanticEvent,encoding,observedSlot,nativeActionHistory,hv]
  refine ⟨nativeActionHistory (G.native H false),fun k ↦ (hslot k).symm,
    nativeActionHistory_chronological _,?_⟩
  have hh := actual_return B hB noise hn changed H hg ht
  change semanticInput first (G.input t)=_
  rw [hh]
  cases first
  · funext i
    fin_cases i <;> simp [semanticInput,encoding,exchange,Equiv.swap_apply_def,
      returned,received] <;> rfl
  · rfl

end
end MindFormal.A666Repairs
