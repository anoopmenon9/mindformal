import MindFormal.Chapters.Ch11.PageReductions.StoreComparison
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory PageReductions.Memory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- PG1.17 and part 7's fixed positive-noise countercase, on the SAME
equal-prior question and loss. The complete internal read attains its lower
bound zero on every finite horizon. The durable external mark also attains
zero. Every external decision therefore has error at least the attained
internal optimum: storage has no universal strict advantage. -/
theorem no_storage_advantage (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (H : ℝ≥0) :
    let fi := fun bit ω ↦
      (((experiment s hs G hG H bit).supportHistory ω).state H,
        fun c k ↦ (experiment s hs G hG H bit).supportRecord H c k ω)
    let fs := fun bit ω ↦
      ((((storeExperiment s hs G hG H bit).supportHistory ω).state H,
        fun c k ↦ (storeExperiment s hs G hG H bit).supportRecord H c k ω),bit)
    let μi := G.μ.map (fi false)
    let νi := G.μ.map (fi true)
    let μs := G.μ.map (fs false)
    let νs := G.μ.map (fs true)
    let Ai := {z | 0 < contrast z.1}
    let As := {z | z.2 = true}
    MeasurableSet Ai ∧ MeasurableSet As ∧ Page.totalVariation μi νi = 1 ∧
    Page.binaryRisk μi νi Ai = 0 ∧ Page.binaryRisk μs νs As = 0 ∧
    (∀ D, 0 ≤ Page.binaryRisk μi νi D) ∧
    (∀ D, Page.binaryRisk μi νi Ai ≤ Page.binaryRisk μs νs D) ∧
    ¬ (∃ D, ∀ A, Page.binaryRisk μs νs D < Page.binaryRisk μi νi A) := by
  intro fi fs μi νi μs νs Ai As
  obtain ⟨hAi,hTV,hRi,hLi⟩ := complete_read_distinction s hs G hG H
  obtain ⟨hAs,hRs,hLs⟩ := store_read_error_zero s hs G hG H
  refine ⟨hAi,hAs,hTV,hRi,hRs,hLi,?_,?_⟩
  · intro D
    rw [hRi]
    exact hLs D
  · rintro ⟨D,hD⟩
    have hh := hD Ai
    rw [hRi] at hh
    exact (not_lt_of_ge (hLs D)) hh

end
end MindFormal.PageConsequences
