import Mathlib
set_option linter.style.header false

namespace MindFormal.A617Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem centered_gaussian_subgaussian (Y : Ω → ℝ) (S : ℝ≥0)
    (hY : HasLaw Y (gaussianReal 0 S) μ) : HasSubgaussianMGF Y S μ := by
  have hid : HasSubgaussianMGF id S (gaussianReal 0 S) := {
    integrable_exp_mul := fun t ↦ integrable_exp_mul_gaussianReal t
    mgf_le := by
      intro t
      rw [mgf_id_gaussianReal]
      simp }
  apply (HasSubgaussianMGF.id_map_iff hY.aemeasurable).mp
  rwa [hY.map_eq]

theorem gaussian_window (Y : Ω → ℝ) (S : ℝ≥0)
    (hY : HasLaw Y (gaussianReal 0 S) μ) {R : ℝ} (hR : 0 ≤ R) (hm : Measurable Y) :
    MeasurableSet {ω | Y ω ∈ Icc (-R) R} ∧
      1-2*Real.exp (-R^2/(2*S)) ≤ μ.real {ω | Y ω ∈ Icc (-R) R} := by
  have hs := centered_gaussian_subgaussian Y S hY
  have hp := hs.measure_ge_le hR
  have hn := hs.neg.measure_ge_le hR
  have hset : MeasurableSet {ω | Y ω ∈ Icc (-R) R} :=
    measurableSet_Icc.preimage hm
  refine ⟨hset,?_⟩
  have hcompl : μ.real {ω | Y ω ∈ Icc (-R) R}ᶜ ≤ 2*Real.exp (-R^2/(2*S)) := by
    calc
      _ ≤ μ.real ({ω | R ≤ Y ω}∪{ω | R ≤ -Y ω}) := measureReal_mono (by
        intro ω hω
        simp only [mem_compl_iff,mem_ofPred_eq,mem_Icc,not_and_or,not_le] at hω
        rcases hω with h|h
        · exact Or.inr (by dsimp; linarith)
        · exact Or.inl h.le)
      _ ≤ μ.real {ω | R ≤ Y ω}+μ.real {ω | R ≤ -Y ω} := measureReal_union_le _ _
      _ ≤ _ := by simpa only [Pi.neg_apply,two_mul] using add_le_add hp hn
  have ht := measureReal_add_measureReal_compl (μ := μ) hset
  rw [probReal_univ] at ht
  linarith

end
end MindFormal.A617Judgment
