import MindFormal.Example.RedundantPrice.Execution
import MindFormal.Run.NativeHeldFocus

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem initial_pulse (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (expanded : Bool) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    ((experiment ε hε expanded G hG).supportHistory ω).pulse 0=
      fun i ↦ if i=(11:Fin 13) then 1 else 0 := by
  let E := experiment ε hε expanded G hG
  let R := E.supportHistory ω
  have he := (E.support_record_event_iff 0 true 0 ω 0 (11:Fin 13)).mp
    (first_focus ε hε hsmall expanded G hG ω 0)
  have hp := native_schedule_held_pulse (R.native 0 true) (11:Fin 13) (m := 1)
    (by
      intro k hk
      have hk0 : k=0 := by omega
      subst k
      simpa using he)
    (t := 0) le_rfl (by simpa using (R.native 0 true).positive_pause)
  change nativeFocusPulse (R.native 0 true) 0=_
  rw [hp]
  funext i
  simp [heldMode,eq_comm]

/-- The initially nonzero cue-to-refusal link has a strictly positive unscaled
sum of both II writers, with the actual entering activity/trace preparation. -/
theorem initial_link_bracket :
    (1-(1/2:ℝ))*(13/50)*(2-13/50)+(1/2)*(1/5)*(13/50-1)=761/5000 ∧
    (0:ℝ)<761/5000 := by norm_num

/-- Both writers before their positive, state-dependent common gain. -/
def writerBracket (d : MindDriftData (Fin 13) 2 Unit Unit) (u q : Fin 13 → ℝ)
    (s : MindState (Fin 13) 2 Unit Unit) (i j : Fin 13) : ℝ :=
  (1-d.β)*d.presence (mindTrace s j)*
      (d.drive (u i) (q i) (mindValue s i)-∑ l,mindRelation s i l*mindActivity s l)+
    d.β*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)

theorem writer_identity (d : MindDriftData (Fin 13) 2 Unit Unit) (u q : Fin 13 → ℝ)
    (s : MindState (Fin 13) 2 Unit Unit) (i j : Fin 13) :
    assembledDrift d u q s (.inl (i,j))=
      writerBracket d u q s i j*d.gain (fun a b ↦ |assembledResidual d u s a b|) := rfl

/-- The printed bracket belongs to the actual initial native path and pulse.
In particular the existing private-cue link is not frozen in this construction. -/
theorem actual_link_write (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (expanded : Bool) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment ε hε expanded G hG).own.data.toPhysicalNoiseData.Good ω) :
    let R := (experiment ε hε expanded G hG).supportHistory ω
    writerBracket R.data (R.input 0) (R.pulse 0) (R.state 0) 1 2=761/5000 ∧
    0 < assembledDrift R.data (R.input 0) (R.pulse 0) (R.state 0) (.inl (1,2)) := by
  let R := (experiment ε hε expanded G hG).supportHistory ω
  have hd : R.data=(mind ε).drift := rfl
  have hb : writerBracket R.data (R.input 0) (R.pulse 0) (R.state 0) 1 2=761/5000 := by
    rw [hd,initial_pulse ε hε hsmall expanded G hG ω,
      test_input ε hε expanded G hG ω hω 0 ⟨le_rfl,horizon_pos.le⟩,actual_start]
    norm_num [writerBracket,mind,EquationInstance.drift,RationalMind.toInstance,data,
      start,mindActivity,mindTrace,mindValue,mindRelation,PageFamily.drive,
      Saturation.magnitude,Saturation.ratio,presentation,Fin.sum_univ_succ]
  refine ⟨hb,?_⟩
  rw [writer_identity,hb,hd]
  apply mul_pos (by norm_num)
  exact (admission hε).gain_positive _ (fun _ _ ↦ abs_nonneg _)

/-- III makes a nonzero actual initial write, using the same prepared values,
traces and primary input that enter the native construction. -/
theorem actual_value_write (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment ε hε expanded G hG).own.data.toPhysicalNoiseData.Good ω) :
    let R := (experiment ε hε expanded G hG).supportHistory ω
    assembledDrift R.data (R.input 0) (R.pulse 0) (R.state 0)
      (.inr (.inr (.inl (11,0,()))))=(27/250)*ε := by
  let R := (experiment ε hε expanded G hG).supportHistory ω
  change assembledDrift (mind ε).drift (R.input 0) (R.pulse 0) (R.state 0) _=_
  rw [test_input ε hε expanded G hG ω hω 0 ⟨le_rfl,horizon_pos.le⟩,actual_start]
  simp only [assembledDrift,Sum.elim]
  rw [response_eq,residual_eq ε start.val start.property]
  norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data,start,mindTrace,
    mindActivity,mindValue,presentation,Fin.sum_univ_succ]
  ring

/-- The cue begins in D7 in both arms, before their native start marks. -/
theorem cue_initially_aware (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) :
    (mind ε).reads.awarenessBar <
      mindActivity (((experiment ε hε expanded G hG).supportHistory ω).state 0) 2 ∧
    mindRelation (((experiment ε hε expanded G hG).supportHistory ω).state 0) 1 2=1 := by
  rw [actual_start]
  norm_num [mind,RationalMind.toInstance,data,start,mindActivity,mindRelation]

end
end MindFormal.RedundantPrice
