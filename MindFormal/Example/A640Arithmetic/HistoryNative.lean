import MindFormal.Example.A640Arithmetic.HistoryPrepare
import MindFormal.Run.RetellingSeparation.NativeRelease

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_score (c : Bool) (i : Fin 8) :
    sourceMind.reads.scores c initial i=(activities i : ℝ) := by
  cases c <;> fin_cases i <;>
    norm_num [sourceMind,TaskPreparations.mind,sourceData,RationalMind.toInstance,
      TaskPreparations.data,PhysicalNativeReads.scores,physicalReadState,initial,prepared,
      mindActivity,mindValue,RationalMind.readMap,linearRead,Fin.sum_univ_succ,activities]

theorem initial_qualifies (c : Bool) : 0 ≤ sourceMind.reads.guards c initial 3 := by
  cases c <;>
    norm_num [sourceMind,TaskPreparations.mind,sourceData,RationalMind.toInstance,
      TaskPreparations.data,PhysicalNativeReads.guards,PhysicalNativeReads.scores,physicalReadState,
      initial,prepared,mindActivity,mindValue,RationalMind.readMap,linearRead,Fin.sum_univ_succ,activities]

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} {taught : Bool} (C : Corridor G taught)
include C

theorem initial_events (H : ℝ≥0) (c : Bool) :
    ((G.native H c).search 0).event=some (0,3) := by
  have hz : G.realPath 0=History.initial := Subtype.ext C.initial
  apply RetellingSeparation.event_at_release _ (G.native H c).initial_release H.coe_nonneg 3
  · rw [C.reads,hz]
    exact initial_qualifies c
  · intro j hj _
    rw [C.reads,hz,initial_score,initial_score]
    fin_cases j <;> first | exact False.elim (hj rfl) | norm_num [activities]

theorem score (t : ℝ) (i : Fin 8) :
    G.reads.scores false (G.realPath t) i=
      mindActivity (G.state t) i+mindValue (G.state t) i 0 ()-mindValue (G.state t) i 1 () := by
  rw [C.reads]
  exact table_output links 0 activities checkingTrace tinyQ (2*tinyQ) (4/25) 20
    (fun i ↦ i==3 || i==4) source_admissible (G.realPath t) i

theorem action_guard (t : ℝ) (i : Fin 8) :
    G.reads.guards false (G.realPath t) i=
      if i=3 ∨ i=4 then G.reads.scores false (G.realPath t) i-4/25 else -1 := by
  rw [C.reads]
  fin_cases i <;> norm_num [sourceMind,TaskPreparations.mind,sourceData,
    RationalMind.toInstance,TaskPreparations.data,PhysicalNativeReads.guards,PhysicalNativeReads.scores]

theorem score_error {t : ℝ} (ht : t∈Icc (0:ℝ) 111) (i : Fin 8) :
    |G.reads.scores false (G.realPath t) i-mindActivity (G.state t) i| < 1/1000000 := by
  rw [C.score]
  have hh := abs_sub (mindValue (G.state t) i 0 ()) (mindValue (G.state t) i 1 ())
  have h0 := C.value_coordinate ht i 0
  have h1 := C.value_coordinate ht i 1
  rw [show mindActivity (G.state t) i+mindValue (G.state t) i 0 ()-
    mindValue (G.state t) i 1 ()-mindActivity (G.state t) i=
      mindValue (G.state t) i 0 ()-mindValue (G.state t) i 1 () by ring]
  have hs : 20000*tiny < 1/1000000 := by norm_num [tiny]
  linarith

/-- Slot zero is the earlier preparation act. Slot one's release is
carried from that act, and its search covers every output rival. -/
theorem first_task_by_margins (w : Fin 8) (hw : w=3 ∨ w=4)
    (hqual : 4/25 ≤ G.reads.scores false (G.realPath 111) w)
    (hrival : ∀ t∈Icc (101:ℝ) 111,∀ j : Fin 8,j≠w → (j=3 ∨ j=4) →
      G.reads.scores false (G.realPath t) j < 4/25) :
    ∃ t∈Ioc (101:ℝ) 111,((G.native horizon false).search 1).event=some (t,w) := by
  have hr : (G.native horizon false).release 1=20 := by
    have he := (G.native horizon false).next_release 0 0 3 (C.initial_events horizon false)
    simpa only [C.pause,zero_add] using he
  obtain ⟨t,ht,he⟩ := native_first_certificate ((G.native horizon false).search 1) w
    (L:=101) (U:=111) (by rw [hr];norm_num) (by norm_num [horizon])
    (fun r hrel hbefore j ↦ by
      rw [hr] at hrel
      rw [C.action_guard]
      split_ifs with ho
      · linarith [C.prepared_outputs ⟨hrel,hbefore.le⟩ j ho]
      · norm_num)
    (by rw [C.action_guard,ite_eq_left hw];linarith)
    (by
      intro r hrt j hj hguard
      rw [C.action_guard] at hguard
      split_ifs at hguard with ho
      · exact False.elim (by linarith [hrival r hrt j hj ho])
      · norm_num at hguard)
  refine ⟨t,⟨?_,ht.2⟩,he⟩
  have hq := (((G.native horizon false).search 1).attained t w he).2.2
  rw [C.action_guard,ite_eq_left hw] at hq
  by_contra hn
  have ht0 : t=101 := by linarith [ht.1]
  subst t
  linarith [C.prepared_outputs (t:=101) (by norm_num) w hw]

end Corridor
end
end MindFormal.A640Arithmetic.History
