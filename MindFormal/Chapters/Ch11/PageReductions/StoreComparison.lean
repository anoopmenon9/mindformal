import MindFormal.Example.PageReductions.MemoryStore
import MindFormal.Chapters.Ch11.PageReductions.MemoryInformation
set_option linter.style.header false

/-! Complete, common-question internal/external comparison for L70.
The question is the prepared/durably recorded bit, with equal priors.
Internal read: whole physical state and both native records.
External read: whole physical state, both native records, and the durable mark.
The internal lower bound is attained; no contraction premise is supplied. -/
namespace MindFormal.PageReductions.Memory
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem store_read_error_zero (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    let f := fun bit ω ↦
      ((((storeExperiment s hs G hG H bit).supportHistory ω).state H,
        fun c k ↦ (storeExperiment s hs G hG H bit).supportRecord H c k ω), bit)
    let μ := G.μ.map (f false)
    let ν := G.μ.map (f true)
    let A := {z | z.2 = true}
    MeasurableSet A ∧ Page.binaryRisk μ ν A = 0 ∧
      (∀ D, 0 ≤ Page.binaryRisk μ ν D) := by
  intro f μ ν A
  have := G.probability
  have hm (b : Bool) : Measurable (f b) :=
    (Page.available_read_measurable (storeExperiment s hs G hG H b)
      H id measurable_id).prodMk measurable_const
  have hA : MeasurableSet A := measurableSet_eq_fun measurable_snd measurable_const
  have hμ : μ.real A = 0 := by
    rw [Measure.real, Measure.map_apply (hm false) hA]
    simp [f, A]
  have hν : ν.real A = 1 := by
    rw [Measure.real, Measure.map_apply (hm true) hA]
    simp [f, A]
  refine ⟨hA, ?_, fun D ↦ div_nonneg
    (add_nonneg (measureReal_nonneg) (measureReal_nonneg)) (by norm_num)⟩
  have hc := probReal_add_probReal_compl (μ := ν) hA
  dsimp [Page.binaryRisk]
  linarith

end
end MindFormal.PageReductions.Memory
