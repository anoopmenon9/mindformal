import MindFormal.Chapters.Ch08.DiagnosticNative
import MindFormal.Chapters.Ch08.ValueWriter

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ValueWitnesses.DiagnosticPair
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The passive full III correction, evaluated on the actual complete
state. All other writers and both clocks remain in that state. -/
def passiveCorrection (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (ω : Ω) (t : ℝ) : ℝ :=
  assembledDrift (nativeHistory false G hG ω).data (passive 0) 0
    ((nativeHistory false G hG ω).state t) (.inr (.inr (.inl (0,0,()))))

set_option maxHeartbeats 800000 in
-- Joint complete coefficients reduce to the primitive finite instance.
theorem passiveCorrection_continuous (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    Continuous (passiveCorrection G hG ω) := by
  let R := nativeHistory false G hG ω
  have hc := (assembledDrift_localLipschitz (extendMindData R.data)
    (extendMindData_regular R.data R.regular)).continuous
  have hs : Continuous (fun t : ℝ ↦ ((passive 0), (0 : Fin 2 → ℝ), R.state t)) := by
    fun_prop
  have he : Continuous (fun t : ℝ ↦ assembledDrift (extendMindData R.data)
      (passive 0) 0 (R.state t) (.inr (.inr (.inl (0,0,()))))) :=
    (continuous_apply _).comp (hc.comp hs)
  apply he.congr
  intro t
  exact congrFun (extendMindData_drift_eq R.data (passive 0) 0 (R.state t)
    (passive_nonnegative 0) (fun _ ↦ by simp)
    (fun i ↦ (R.realPath t).property.2 i)) _

theorem passiveCorrection_zero (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    passiveCorrection G hG ω 0 = -(1/2 : ℝ) := by
  unfold passiveCorrection
  rw [physicalGlobal_state_zero]
  change assembledDrift (canonicalPresenceData mind.drift) (passive 0) 0
    (state false) (.inr (.inr (.inl (0,0,())))) = _
  change assembledDrift mind.drift (passive 0) 0
    (state false) (.inr (.inr (.inl (0,0,())))) = _
  exact entering_write false 0 0

/-- Continuity gives a genuine interval of ongoing correction, rather
than just a nonzero value at one null time. -/
theorem continuing_passive_correction (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (ω : Ω) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/16000 ∧
      ∀ t ∈ Icc (0:ℝ) h, passiveCorrection G hG ω t < -1/4 := by
  have hc := (passiveCorrection_continuous G hG ω).continuousAt (x := 0)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, passiveCorrection G hG ω t < -1/4 :=
    hc.eventually (Iio_mem_nhds (by rw [passiveCorrection_zero]; norm_num))
  obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min (1/16000) (e/2), lt_min (by norm_num) (by linarith),
    min_le_left _ _, ?_⟩
  intro t ht
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  exact ht.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))

theorem cost_input_eq (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (ω : Ω)
    (good : (experiment false G hG).data.toPhysicalNoiseData.Good ω)
    (none : (((nativeHistory false G hG ω).native H false).search 0).event = none)
    (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) :
    (nativeHistory false G hG ω).input t = passive 0 := by
  have hi := no_action_no_diagnostic G hG H ω good none t ht
  funext i
  fin_cases i
  · rw [native_input false G hG H ω good t ht]
    rfl
  · exact hi

/-- Avoidance leaves the full III drift nonzero on a nonempty interval.
The actual input and the primitive reference input are identified first. -/
theorem continuing_native_correction (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (hH : 1/16000 ≤ (H:ℝ)) (ω : Ω)
    (good : (experiment false G hG).data.toPhysicalNoiseData.Good ω)
    (none : (((nativeHistory false G hG ω).native H false).search 0).event = none) :
    ∃ h : ℝ, 0 < h ∧ h ≤ H ∧ ∀ t ∈ Icc (0:ℝ) h,
      assembledDrift (nativeHistory false G hG ω).data
        ((nativeHistory false G hG ω).input t) ((nativeHistory false G hG ω).pulse t)
        ((nativeHistory false G hG ω).state t)
        (.inr (.inr (.inl (0,0,())))) < -1/4 := by
  obtain ⟨h, hp, hh, hc⟩ := continuing_passive_correction G hG ω
  refine ⟨h, hp, hh.trans hH, fun t ht ↦ ?_⟩
  rw [cost_input_eq G hG H ω good none t ⟨ht.1, ht.2.trans (hh.trans hH)⟩]
  exact hc t ht

/-- The monotone opponent read has the required two directions exactly;
no universal claim about every allowed output read is made. -/
theorem opponent_directions (s : NativeReadState 2 Unit) (a : ℝ) :
    mind.reads.output ⟨(s.val.1, fun b u ↦ s.val.2 b u + if b = 0 then a else 0),
      s.property⟩ = mind.reads.output s + a ∧
    mind.reads.output ⟨(s.val.1, fun b u ↦ s.val.2 b u + if b = 1 then a else 0),
      s.property⟩ = mind.reads.output s - a := by
  constructor <;> simp only [(ChoicePreparations.Awareness.reads 1 _).1] <;>
    norm_num <;> ring

end
end MindFormal.ValueWitnesses.DiagnosticPair
