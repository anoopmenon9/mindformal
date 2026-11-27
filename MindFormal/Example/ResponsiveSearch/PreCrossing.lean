import MindFormal.Example.ResponsiveSearch.ReferenceOutcomes
import MindFormal.Example.ResponsiveSearch.Native
import MindFormal.Example.ResponsiveSearch.Entry
import MindFormal.Run.ResponsivePerturbation.NativePrefix

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The deterministic reply example's genuine native pre-crossing regime.
Action-time changes do not change input before the fixed later reply. -/
namespace MindFormal.ResponsiveSearch
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Native initial focus at the modified preparation, independently of V's
nearby action threshold and of the future timestamp-dependent reply. -/
theorem discontinuous_first_focus (χ : ℝ) (hχ : 0 < χ) (a : ℚ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (tstar : ℝ) (ω : Ω) (H : ℝ≥0) :
    (experiment χ hχ a (3/10) G hG (discontinuousWorld χ a G tstar)).supportRecord
      H true 0 ω = (0,Sum.inl 1) := by
  let E := experiment χ hχ a (3/10) G hG (discontinuousWorld χ a G tstar)
  let R := E.supportHistory ω
  have hx (i : Fin 3) : mindActivity (R.state 0) i = ![1/50,3/10,1/10] i := by
    rw [actual_start]
    fin_cases i <;> norm_num [E,R,experiment,start,mindActivity]
  have hy (i : Fin 3) : R.reads.scores true (R.realPath 0) i =
      ![1/50,3/10,1/10] i-1/1000 := by
    rw [actual_score,actual_start]
    fin_cases i <;> norm_num [E,R,experiment,start,mindActivity,mindValue]
  have hg : 0 ≤ R.reads.guards true (R.realPath 0) 1 := by
    change 0 ≤ min (mindActivity (R.state 0) 1-_) (R.reads.scores true (R.realPath 0) 1-_)
    rw [hx,hy]
    change 0 ≤ min ((3/10:ℝ)-((1/5:ℚ):ℝ)) ((3/10:ℝ)-1/1000-((1/4:ℚ):ℝ))
    norm_num
  obtain ⟨t,ht,he⟩ := native_first_certificate ((R.native H true).search 0) 1
    (L := 0) (U := 0) (by rw [(R.native H true).initial_release]) H.coe_nonneg
    (fun s hs hlt _ ↦ by rw [(R.native H true).initial_release] at hs; linarith)
    hg (by
      intro s hs j hj _
      have hz : s = 0 := le_antisymm hs.2 hs.1
      subst s
      refine ⟨hg,?_⟩
      rw [hy,hy]
      fin_cases j <;> norm_num at *)
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  subst t
  rw [E.support_record_eq,he]
  rfl

/-- The actual focus is j until the first refractory period ends. -/
theorem discontinuous_pulse (χ : ℝ) (hχ : 0 < χ) (a : ℚ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (tstar : ℝ) (ω : Ω) (t : ℝ) (ht : t ∈ Ico (0:ℝ) (1/5)) :
    ((experiment χ hχ a (3/10) G hG (discontinuousWorld χ a G tstar)).supportHistory ω).pulse t =
      ![0,1,0] := by
  let E := experiment χ hχ a (3/10) G hG (discontinuousWorld χ a G tstar)
  have he := (E.support_record_event_iff 1 true 0 ω 0 1).mp
    (discontinuous_first_focus χ hχ a G hG tstar ω 1)
  funext i
  have hh := ResponsivePerturbation.first_focus_pulse (E.supportHistory ω) 1 1 he t
    ⟨ht.1,by norm_num; linarith [ht.2]⟩ (by
      have hp : (E.supportHistory ω).pause true = (1/5:ℝ) := by
        change (mind χ a).pause true = (1/5:ℝ)
        norm_num [mind,RationalMind.toInstance,data]
      rw [hp]; exact ht.2) i
  rw [hh]
  fin_cases i <;> norm_num

/-- Before the fixed reply time, the actual input is the same cue-only
presentation even if V has already fired. -/
theorem discontinuous_input_before (χ : ℝ) (hχ : 0 < χ) (a : ℚ)
    (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (tstar : ℝ) (ω : Ω)
    (hω : (experiment χ hχ a (3/10) G hG
      (discontinuousWorld χ a G tstar)).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : t ∈ Ico (0:ℝ) (1/4)) :
    ((experiment χ hχ a (3/10) G hG (discontinuousWorld χ a G tstar)).supportHistory ω).input t =
      presentation 0 := by
  classical
  let E := experiment χ hχ a (3/10) G hG (discontinuousWorld χ a G tstar)
  rw [physicalGlobal_input_eq (E.supportHistory ω) t.toNNReal t
    ⟨ht.1,Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change (if E.own.data.toPhysicalNoiseData.Good ω then
    presentation (discontinuousSelect tstar t (actionPast t _)) else 0) = _
  rw [ite_eq_left hω]
  have ht' : ¬ (4:ℝ)⁻¹ ≤ t := by norm_num; linarith [ht.2]
  simp [discontinuousSelect,ht']

/-- The zero-driver reference recomputes the same pre-reply input from its
own history; it does not copy any actual future record. -/
theorem discontinuous_reference_input_before (a : ℚ) (tstar t : ℝ)
    (ht : t ∈ Ico (0:ℝ) (1/4)) :
    (referenceData a (3/10) (discontinuousSelect tstar)
      (discontinuousSelect_measurable tstar)).input t = presentation 0 := by
  let R := referenceData a (3/10) (discontinuousSelect tstar)
    (discontinuousSelect_measurable tstar)
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht.1,Real.le_coe_toNNReal t⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht.1]
  change presentation (discontinuousSelect tstar t (actionPast t _)) = _
  have ht' : ¬ (4:ℝ)⁻¹ ≤ t := by norm_num; linarith [ht.2]
  simp [discontinuousSelect,ht']

end
end MindFormal.ResponsiveSearch
