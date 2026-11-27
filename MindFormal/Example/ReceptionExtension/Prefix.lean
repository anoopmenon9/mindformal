import MindFormal.Example.ReceptionExtension.World
import MindFormal.Example.ReceptionExtension.Reference
import MindFormal.Run.NativeHeldFocus
import MindFormal.Equations.NativeCompletion

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceptionExtension
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq

theorem start_guards (γ ε h : ℝ) (c : Bool) (i : Fin 2) :
    (mind γ ε h).reads.guards c start i=1/4 := by
  cases c <;> norm_num [PhysicalNativeReads.guards,mind,data,RationalMind.toInstance,
    RationalMind.readMap,linearRead_apply,physicalReadState,start,mindActivity,mindValue,
    Fin.sum_univ_succ]

/-- Both native clocks start with the source's priority label two. -/
theorem initial_event (D : PhysicalGlobalData 2 2 Unit Unit) (γ ε h H : ℝ)
    (hH : 0 ≤ H) (hs : D.start=start) (hr : D.reads=(mind γ ε h).reads) (c : Bool) :
    ((D.native H c).search 0).event=some (0,0) := by
  have hz : D.realPath 0=start := by
    apply Subtype.ext
    exact (physicalGlobal_state_zero D).trans (congrArg Subtype.val hs)
  have hrel := (D.native H c).initial_release
  have he := (native_release_iff ((D.native H c).search 0)
    (by rw [hrel]; exact hH) 0).mpr
    ⟨by rw [hrel,hz,hr,start_guards]; norm_num,
      fun j _ ↦ by rw [hrel,hz,hr,start_scores,start_scores],
      fun j _ _ ↦ Fin.zero_le j⟩
  simpa only [hrel] using he

def firstHistory : FiniteActionHistory (Fin 2) :=
  ⟨fun k ↦ if k=0 then (0,Sum.inl 0) else emptyActionSlot _,
    ⟨1,fun k hk ↦ by simp [show k≠0 by omega]⟩⟩

/-- Refractoriness determines every received slot before the second
release. No restriction on a desired actual history is supplied. -/
theorem past_first {guard score : ℝ → Fin 2 → ℝ} {H pause t : ℝ}
    (S : NativeSchedule guard score H pause)
    (he : (S.search 0).event=some (0,0)) (ht : 0<t) (hp : t≤pause) :
    actionPast t (nativeActionHistory S)=firstHistory := by
  apply Subtype.ext
  funext k
  by_cases hk : k=0
  · subst k
    simp [actionPast,nativeActionHistory,he,firstHistory,ht]
  · cases hf : (S.search k).event with
    | none => simp [actionPast,nativeActionHistory,hf,firstHistory,hk,emptyActionSlot]
    | some p =>
      have hl := native_event_time_lower S k p.1 p.2 hf
      have hn : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
      have hp' : pause ≤ (k:ℝ)*pause := by
        simpa using mul_le_mul_of_nonneg_right hn S.positive_pause.le
      have hpt : ¬p.1<t := not_lt_of_ge (hp.trans (hp'.trans hl))
      simp [actionPast,nativeActionHistory,hf,firstHistory,hk,hpt]

theorem returned_first (h t : ℝ) (ht : t<2*h) :
    returnedInput h t firstHistory=calendar h t := by
  have hp : recent h t firstHistory := by
    exact ⟨0,0,by simp [firstHistory],by simpa [firstHistory] using ht⟩
  have hl : ¬lastOne firstHistory := by
    rintro ⟨k,hk,-⟩
    by_cases hk0 : k=0 <;> simp [firstHistory,hk0,emptyActionSlot] at hk
  by_cases hc : t<h <;> funext i <;> fin_cases i <;>
    norm_num [returnedInput,calendar,hp,hl,hc,inputBefore,inputAfter]

theorem finite_history_native (D : PhysicalGlobalData 2 2 Unit Unit) (H : ℝ≥0) (c : Bool) :
    ((D.toFinite H).coupledHistory c).val=nativeActionHistory (D.native H c) := by
  rw [(physical_coupled_solution (D.toFinite H)).2 c]
  apply Subtype.ext
  funext k
  simp only [nativeActionHistory,physicalGlobal_native_event]
  rfl

/-- The source calendar is a consequence of the initial qualification
and both positive pauses, on the whole open interval used in the equation. -/
theorem native_calendar (D : PhysicalGlobalData 2 2 Unit Unit) (γ ε h : ℝ)
    (hh : 0<h) (hs : D.start=start) (hr : D.reads=(mind γ ε h).reads)
    (hp : D.pause=fun _ ↦ 2*h)
    (hw : D.read=fun t hist ↦ returnedInput h t hist) :
    ∀ t ∈ Ioo (0:ℝ) (2*h), D.input t=calendar h t ∧ D.pulse t=firstFocus := by
  let H : ℝ≥0 := ⟨2*h,by positivity⟩
  intro t ht
  have he (c) := initial_event D γ ε h H H.coe_nonneg hs hr c
  constructor
  · rw [physicalGlobal_input_eq D H t ⟨ht.1.le,ht.2.le⟩]
    change D.read (max t 0) (actionPast (max t 0)
      ((D.toFinite H).coupledHistory false).val)=_
    rw [max_eq_left ht.1.le,hw,finite_history_native,
      past_first _ (he false) ht.1 (by rw [hp]; exact ht.2.le)]
    exact returned_first h t ht.2
  · have hf := native_schedule_held_pulse (D.native H true) (0:Fin 2) (m := 1)
      (by
        intro k hk
        have hk0 : k=0 := by omega
        subst k
        simpa using he true)
      ht.1.le (by simpa [hp] using ht.2)
    rw [show D.pulse t=nativeFocusPulse (D.native H true) t from
      funext fun i ↦ physicalGlobal_native_focus_field D H t ⟨ht.1.le,ht.2.le⟩ i,hf]
    funext i
    simp [heldMode,firstFocus,eq_comm]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- RV1.6 on the original own-noise constructor, from its common state. -/
def newExperiment (γ ε h : ℝ) (hγ : 0≤γ) (hε : 0<ε) (hh : 0<h)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) :
    StateExperiment Ω 2 2 Unit Unit Coord :=
  experiment γ ε h hγ hε hh G hG (newWorld ε h G)
    ⟨fun _ ↦ start,measurable_const⟩
    (by let := G.probability; exact memLp_const _) ⟨2*h,by positivity⟩

end
end MindFormal.ReceptionExtension
