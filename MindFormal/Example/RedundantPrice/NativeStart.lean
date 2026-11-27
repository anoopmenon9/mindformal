import MindFormal.Example.RedundantPrice.Worlds
import MindFormal.Example.TaskPreparations.NativeActs

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The first action, native lockout and strict-past test stream are derived
from the preparation. No event calendar or chosen focus is supplied. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory RetainedClock
open scoped NNReal
attribute [local instance] Classical.propDecidable Classical.decEq
variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_output (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ) (i : Fin 13) :
    let E := experiment ε hε expanded G hG
    (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i =
      mindActivity ((E.supportHistory ω).state t) i+
        mindValue ((E.supportHistory ω).state t) i 0 ()-
        mindValue ((E.supportHistory ω).state t) i 1 () := output_eq ε _

theorem actual_attention (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ) (i : Fin 13) :
    let E := experiment ε hε expanded G hG
    (E.supportHistory ω).reads.scores true ((E.supportHistory ω).realPath t) i =
      mindActivity ((E.supportHistory ω).state t) i+ε*
        (mindValue ((E.supportHistory ω).state t) i 0 ()-
          mindValue ((E.supportHistory ω).state t) i 1 ()) := attention_eq ε _

theorem output_iff (ε : ℝ) (i : Fin 13) :
    (mind ε).reads.outputs i = true ↔ i=0 ∨ i=1 := by
  simp [mind,RationalMind.toInstance,data]

theorem first_act (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    (experiment ε hε expanded G hG).supportRecord H false 0 ω =
      (0,Sum.inl (0:Fin 13)) := by
  let E := experiment ε hε expanded G hG
  apply TaskPreparations.act_at_release E ω H 0 0 (0:Fin 13)
    ((E.supportHistory ω).native H false).initial_release H.coe_nonneg
  · apply (output_iff ε _).mpr
    exact Or.inl rfl
  · rw [actual_output,actual_start]
    norm_num [E,experiment,mind,RationalMind.toInstance,data,start,mindActivity,mindValue]
  · intro j hj ho
    have hj01 := (output_iff ε j).mp ho
    rw [actual_output,actual_output,actual_start]
    rcases hj01 with rfl | rfl
    · exact False.elim (hj rfl)
    · norm_num [start,mindActivity,mindValue]

theorem test_release (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω) (H : ℝ≥0) :
    (((experiment ε hε expanded G hG).supportHistory ω).native H false).release 1 =
      horizon := by
  have hh := TaskPreparations.next_release_of_record
    (experiment ε hε expanded G hG) ω H 0 0 (0:Fin 13)
    (first_act ε hε expanded G hG ω H)
  simpa [experiment,mind] using hh

/-- Initial IV selects the primary reward carrier; all subsequent pulses stay native. -/
theorem first_focus (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10000000)
    (expanded : Bool) (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (H : ℝ≥0) :
    (experiment ε hε expanded G hG).supportRecord H true 0 ω =
      (0,Sum.inl (11:Fin 13)) := by
  let E := experiment ε hε expanded G hG
  let R := E.supportHistory ω
  have hy (i : Fin 13) : R.reads.scores true (R.realPath 0) i =
      (if i=0 ∨ i=1 then 1/5 else if i=2 then 13/50 else if i=11 then 1/2 else 0)+
      ε*(if i=0 then 17/100 else 0) := by
    rw [actual_attention,actual_start]
    simp [start,mindActivity,mindValue]
  have hx : mindActivity (R.state 0) (11:Fin 13) = 1/2 := by
    rw [actual_start]; norm_num [start,mindActivity]
  have hyf : R.reads.scores true (R.realPath 0) (11:Fin 13) = 1/2 := by
    rw [hy]; norm_num
  have hguard : 0 ≤ R.reads.guards true (R.realPath 0) (11:Fin 13) := by
    change 0 ≤ min (mindActivity (R.state 0) (11:Fin 13)-_)
      (R.reads.scores true (R.realPath 0) (11:Fin 13)-_)
    rw [hx,hyf]
    change 0 ≤ min ((1/2:ℝ)-((23/100:ℚ):ℝ)) (1/2-((1/10:ℚ):ℝ))
    norm_num
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H true).search 0) (11:Fin 13)
    (L := 0) (U := 0) (by rw [(R.native H true).initial_release]) H.coe_nonneg
    (fun s hs hlt j ↦ by rw [(R.native H true).initial_release] at hs; linarith)
    hguard (by
      intro s hs j hj _
      have hz : s=0 := le_antisymm hs.2 hs.1
      subst s
      refine ⟨hguard,?_⟩
      rw [hy,hyf,ite_eq_right hj]
      split_ifs <;> linarith)
  have ht0 : t=0 := le_antisymm ht.2 ht.1
  subst t
  rw [E.support_record_eq,he]
  rfl

/-- No second action is in the strict past before or at the native test release. -/
theorem test_input (ε : ℝ) (hε : 0 < ε) (expanded : Bool)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G) (ω : Ω)
    (hω : (experiment ε hε expanded G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) horizon) :
    let E := experiment ε hε expanded G hG
    (E.supportHistory ω).input t = presentation expanded none := by
  let E := experiment ε hε expanded G hG
  let R := E.supportHistory ω
  let h := ((R.toFinite t.toNNReal).coupledHistory false).val
  have hs : ((actionPast t h).val 1).2 = Sum.inr () := by
    change (if (E.supportRecord t.toNNReal false 1 ω).1<t
      then E.supportRecord t.toNNReal false 1 ω else emptyActionSlot (Fin 13)).2 = _
    rw [E.support_record_eq]
    cases he : ((R.native t.toNNReal false).search 1).event with
    | none => simp [emptyActionSlot]
    | some p =>
      obtain ⟨s,i⟩ := p
      have ha := ((R.native t.toNNReal false).search 1).attained s i he
      have hr := test_release ε hε expanded G hG ω t.toNNReal
      change (R.native t.toNNReal false).release 1 = horizon at hr
      rw [hr] at ha
      have hnt : ¬s<t := not_lt.mpr (ht.2.trans ha.1)
      simp only [Option.elim_some,hnt,ite_false,emptyActionSlot]
  have hi : nextIndex (actionPast t h) ≤ 1 := by
    let : DecidableEq (Fin 13) := fun a b ↦ Classical.propDecidable (a=b)
    exact Nat.find_min' (exists_empty _) hs
  have hm : returnMark (actionPast t h) = none := by rw [returnMark,ite_eq_left hi]
  change R.input t = _
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht.1,Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    presentation expanded (returnMark (actionPast t h)) else 0) = _
  rw [ite_eq_left hω,hm]

end
end MindFormal.RedundantPrice
