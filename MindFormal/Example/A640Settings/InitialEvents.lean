import MindFormal.Example.A640Settings.Primitives

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A640Settings.Native
noncomputable section
open Set MeasureTheory
open scoped NNReal

def winner (mode : Fin 3) (c : Bool) : Fin 3 := if c then focusIndex mode else 2

/-- Both initial events are derived from the native guards and strict
score orders, for every driver. This includes the different IV/V winners
in the new-trace case. The old-goal awareness bar may later be chosen
anywhere in this interval; it cannot change the initial races. -/
theorem initial_events (G : PhysicalGlobalData 3 2 Unit Unit) (mode : Fin 3) (high : Bool)
    (a : ℝ) (ha : a ≤ 1/4) (hi : G.state 0=(initial mode).val)
    (hr : G.reads=(mind mode high 1 a).reads) (H : ℝ≥0) (c : Bool) :
    ((G.native H c).search 0).event=some (0,winner mode c) := by
  have hz : G.realPath 0=initial mode := Subtype.ext hi
  apply RetellingSeparation.event_at_release _ (G.native H c).initial_release H.coe_nonneg (winner mode c)
  · rw [hr,hz]
    cases c <;> fin_cases mode <;>
      norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
        PhysicalNativeReads.guards,physicalReadState,PageFamily.score,initial,
        mindActivity,mindValue,winner,focusIndex,A595Carried.Source.withGain,smoothDriveInstance,
        data,A595Carried.Nonidentification.data,RationalMind.toInstance,min_def] <;>
        split_ifs <;> linarith
  · intro j hj hq
    change 0≤G.reads.guards c (G.realPath 0) j at hq
    rw [hr,hz] at hq ⊢
    cases c <;> fin_cases mode <;> fin_cases j <;>
      norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
        PhysicalNativeReads.guards,PhysicalNativeReads.scores,physicalReadState,PageFamily.score,initial,
        mindActivity,mindValue,winner,focusIndex,A595Carried.Source.withGain,smoothDriveInstance,
        data,A595Carried.Nonidentification.data,RationalMind.toInstance,min_def] at *

theorem pulse_eq (G : PhysicalGlobalData 3 2 Unit Unit) (mode : Fin 3) (high : Bool)
    (a : ℝ) (ha : a ≤ 1/4) (hi : G.state 0=(initial mode).val)
    (hr : G.reads=(mind mode high 1 a).reads) (hp : G.pause true=1)
    (H : ℝ≥0) {t : ℝ} (ht : t∈Icc (0:ℝ) H) (ht1 : t<1) :
    G.pulse t=focus mode := by
  exact A595Carried.first_focus G H (focusIndex mode)
    (initial_events G mode high a ha hi hr H true) ht (by rw [hp]; exact ht1)

def reference (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) : PhysicalGlobalData 3 2 Unit Unit :=
  (program mode).nativeReference (mind mode high 1 a) (admitted mode high (by norm_num) ha) (initial mode)

theorem reference_initial (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) :
    (reference mode high a ha).state 0=(initial mode).val := physicalGlobal_state_zero _

theorem reference_pause (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (c : Bool) :
    (reference mode high a ha).pause c=1 := by
  change (mind mode high 1 a).pause c=1
  norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
    A595Carried.Source.withGain,smoothDriveInstance,data,A595Carried.Nonidentification.data,RationalMind.toInstance]

theorem reference_return (mode : Fin 3) (high : Bool) (a : ℝ) (ha : 0≤a) (ha1 : a≤1/4)
    (H : ℝ≥0) {t : ℝ} (ht : t∈Ioc (0:ℝ) H) (ht1 : t≤1) :
    (reference mode high a ha).input t=after mode := by
  rw [A595Carried.first_return _ H 2
    (initial_events _ mode high a ha1 (reference_initial mode high a ha) rfl H false) ht
    (by rw [reference_pause]; exact ht1)]
  change returned mode (A595Carried.firstRecord 2)=_
  simp [returned,A595Carried.firstRecord]

end
end MindFormal.A640Settings.Native
