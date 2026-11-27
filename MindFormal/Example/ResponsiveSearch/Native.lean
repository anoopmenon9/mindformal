import MindFormal.Example.ResponsiveSearch.Certificate
import MindFormal.Example.TaskPreparations.NativeActs

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The returned presentation is triggered by V's actual first event. There is
no external calendar of acts and no hypothesis supplying a winning record. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The source preparation is the actual global run's time-zero state. -/
theorem actual_start (χ : ℝ) (hχ : 0 < χ) (a : ℚ) (xj : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind χ a) G) (ω : Ω) :
    ((experiment χ hχ a xj G hG W).supportHistory ω).state 0 = (start xj).val := by
  rw [physicalGlobal_state_zero]
  rfl

/-- Both read scores are the printed moving two-value score on the actual state. -/
theorem actual_score (χ : ℝ) (hχ : 0 < χ) (a : ℚ) (xj : ℝ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind χ a) G) (ω : Ω) (c : Bool) (t : ℝ) (i : Fin 3) :
    let E := experiment χ hχ a xj G hG W
    (E.supportHistory ω).reads.scores c ((E.supportHistory ω).realPath t) i =
      mindActivity ((E.supportHistory ω).state t) i+
        (mindValue ((E.supportHistory ω).state t) i 0 ()-
          mindValue ((E.supportHistory ω).state t) i 1 ())/100 := by
  cases c
  · exact (score_eq χ a _).1
  · exact (score_eq χ a _).2

/-- V selects j at zero in every source delayed-return world, before any return. -/
theorem first_act (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind χ (1/4)) G) (ω : Ω) (H : ℝ≥0) :
    (experiment χ hχ (1/4) (4/5) G hG W).supportRecord H false 0 ω = (0,Sum.inl 1) := by
  let E := experiment χ hχ (1/4) (4/5) G hG W
  apply TaskPreparations.act_at_release E ω H 0 0 1
    ((E.supportHistory ω).native H false).initial_release H.coe_nonneg
  · norm_num [E,experiment,mind,RationalMind.toInstance,data]
  · rw [actual_score,actual_start]
    norm_num [E,experiment,mind,RationalMind.toInstance,data,start,mindActivity,mindValue]
  · intro j hj ho
    have he : j = 1 := by
      simpa [E,experiment,mind,RationalMind.toInstance,data] using ho
    exact False.elim (hj he)

/-- IV also selects j at zero: all three current scores and both guards are tested. -/
theorem first_focus (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (W : ConstructedWorld (mind χ (1/4)) G) (ω : Ω) (H : ℝ≥0) :
    (experiment χ hχ (1/4) (4/5) G hG W).supportRecord H true 0 ω = (0,Sum.inl 1) := by
  let E := experiment χ hχ (1/4) (4/5) G hG W
  let R := E.supportHistory ω
  have hx (i : Fin 3) : mindActivity (R.state 0) i = ![1/50,4/5,1/10] i := by
    rw [actual_start]
    fin_cases i <;> norm_num [E,R,experiment,start,mindActivity]
  have hy (i : Fin 3) : R.reads.scores true (R.realPath 0) i =
      ![1/50,4/5,1/10] i-1/1000 := by
    rw [actual_score,actual_start]
    fin_cases i <;> norm_num [E,R,experiment,start,mindActivity,mindValue]
  have hguard : 0 ≤ R.reads.guards true (R.realPath 0) 1 := by
    change 0 ≤ min (mindActivity (R.state 0) 1-_) (R.reads.scores true (R.realPath 0) 1-_)
    rw [hx,hy]
    change 0 ≤ min ((4/5:ℝ)-((1/5:ℚ):ℝ)) ((4/5:ℝ)-1/1000-((1/4:ℚ):ℝ))
    norm_num
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H true).search 0) 1
    (L := 0) (U := 0) (by rw [(R.native H true).initial_release]) H.coe_nonneg
    (fun s hs hlt j ↦ by rw [(R.native H true).initial_release] at hs; linarith)
    hguard (by
      intro s hs j hj _
      have hz : s = 0 := le_antisymm hs.2 hs.1
      subst s
      refine ⟨hguard,?_⟩
      rw [hy,hy]
      fin_cases j <;> norm_num at *)
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  subst t
  rw [E.support_record_eq,he]
  rfl

/-- Exact native returned input, including the strict-past endpoint at zero. -/
theorem delayed_input (χ : ℝ) (hχ : 0 < χ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (delay : ℝ) (hdelay : 0 < delay) (loss : Bool)
    (draw : Ω → Bool) (hd : Measurable[G.filtration 0] draw) (ω : Ω)
    (hω : (experiment χ hχ (1/4) (4/5) G hG
      (delayedWorld χ G delay loss draw hd)).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : 0 ≤ t) :
    let E := experiment χ hχ (1/4) (4/5) G hG (delayedWorld χ G delay loss draw hd)
    (E.supportHistory ω).input t =
      presentation (if delay ≤ t then if draw ω then 1 else 2 else if loss then 1 else 0) := by
  let E := experiment χ hχ (1/4) (4/5) G hG (delayedWorld χ G delay loss draw hd)
  change (E.supportHistory ω).input t = _
  rw [physicalGlobal_input_eq (E.supportHistory ω) t.toNNReal t
    ⟨ht,Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    presentation (delayedSelect delay loss (draw ω) t (actionPast t _)) else 0) = _
  rw [ite_eq_left hω]
  have hf := first_act χ hχ G hG (delayedWorld χ G delay loss draw hd) ω t.toNNReal
  change (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).val.val 0 =
    (0,Sum.inl 1) at hf
  unfold delayedSelect
  dsimp only [actionPast]
  simp only [hf]
  by_cases hp : 0 < t
  · simp [hp]
  · have ht0 : t = 0 := le_antisymm (not_lt.mp hp) ht
    subst t
    simp [emptyActionSlot,not_le.mpr hdelay]

end
end MindFormal.ResponsiveSearch
