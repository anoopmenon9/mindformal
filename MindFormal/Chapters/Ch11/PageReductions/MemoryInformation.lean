import MindFormal.Example.PageReductions.MemoryContrast
import MindFormal.Chapters.Ch11.InformationOwn
set_option linter.style.header false

/-! The invariant's information consequence uses the existing complete state
and both timed records, with the same equal-prior binary risk as PG1.17. -/
namespace MindFormal.PageReductions.Memory
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The measurable complete-state decision reads the retained contrast. -/
theorem contrast_measurable : Measurable contrast := by
  unfold contrast mindValue
  fun_prop

/-- On each prepared bit the decision error is zero, at every finite horizon. -/
theorem contrast_error_zero (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) (bit : Bool) :
    G.μ {ω | ¬ ((0 < contrast
      (((experiment s hs G hG H bit).supportHistory ω).state H)) ↔ bit = true)} = 0 := by
  apply ae_iff.mp
  filter_upwards [retained_bit s hs G hG H bit] with ω hω
  exact hω H ⟨H.property, le_rfl⟩

/-- TV is one on the whole available read, not just on the two-value projection.
This also rules out a strict error advantage for a store on this same bit task. -/
theorem complete_read_distinction (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    let f := fun bit ω ↦
      (((experiment s hs G hG H bit).supportHistory ω).state H,
        fun c k ↦ (experiment s hs G hG H bit).supportRecord H c k ω)
    let μ := G.μ.map (f false)
    let ν := G.μ.map (f true)
    let A := {z | 0 < contrast z.1}
    MeasurableSet A ∧ Page.totalVariation μ ν = 1 ∧
      Page.binaryRisk μ ν A = 0 ∧
      (∀ D, 0 ≤ Page.binaryRisk μ ν D) := by
  intro f μ ν A
  have := G.probability
  have hm (b : Bool) : Measurable (f b) :=
    Page.available_read_measurable (experiment s hs G hG H b) H id measurable_id
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (contrast_measurable.comp measurable_fst)
  have he (b : Bool) : G.μ {ω | 0 < contrast
      (((experiment s hs G hG H b).supportHistory ω).state H)} =
      if b then 1 else 0 := by
    have ha : {ω | 0 < contrast
        (((experiment s hs G hG H b).supportHistory ω).state H)} =ᵐ[G.μ]
        {ω | b = true} := by
      filter_upwards [retained_bit s hs G hG H b] with ω hω
      exact propext (hω H ⟨H.property, le_rfl⟩)
    rw [measure_congr ha]
    cases b <;> simp
  have hμ : μ.real A = 0 := by
    rw [Measure.real, Measure.map_apply (hm false) hA]
    change (G.μ {ω | 0 < contrast
      (((experiment s hs G hG H false).supportHistory ω).state H)}).toReal = 0
    rw [he false]
    rfl
  have hν : ν.real A = 1 := by
    rw [Measure.real, Measure.map_apply (hm true) hA]
    change (G.μ {ω | 0 < contrast
      (((experiment s hs G hG H true).supportHistory ω).state H)}).toReal = 1
    rw [he true]
    rfl
  have htv := Page.totalVariation_attained μ ν
  have hlow := htv.2 A hA
  rw [hμ, hν] at hlow
  have hu : Page.totalVariation μ ν ≤ 1 := by
    rw [htv.1]
    linarith [measureReal_nonneg (μ := μ) (s := Page.densityDecision μ ν),
      measureReal_le_one (μ := ν) (s := Page.densityDecision μ ν)]
  have hv : Page.totalVariation μ ν = 1 := by norm_num at hlow; linarith
  refine ⟨hA, hv, ?_, fun D ↦ ?_⟩
  · have hc := probReal_add_probReal_compl (μ := ν) hA
    dsimp [Page.binaryRisk]
    linarith
  · exact div_nonneg (add_nonneg (measureReal_nonneg) (measureReal_nonneg)) (by norm_num)

end
end MindFormal.PageReductions.Memory
