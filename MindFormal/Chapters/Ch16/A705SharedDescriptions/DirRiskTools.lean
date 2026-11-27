import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirRisk

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38 tools: a binary read's squared risk against a binary target, from an event of
probability at least `1 − 1/128`: at most `1/128` when the read is right on the event, at least
`m − 1/128` when it is wrong on the event's part of a set of mass `m`. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A pair mind's squared risk: its read `R` against the target `Z`. -/
def pairRisk (μ : Measure Ω) (Z R : Ω → ℝ) : ℝ := ∫ ω, (Z ω - R ω) ^ 2 ∂μ

theorem risk_le_of_event {R Z : Ω → ℝ} (hR : Measurable R) (hZ : Measurable Z)
    (hR01 : ∀ ω, R ω = 0 ∨ R ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1) {good : Set Ω}
    (hgm : MeasurableSet good) (hmass : 1 - 1 / 128 ≤ μ.real good) (h : ∀ ω ∈ good, R ω = Z ω) :
    pairRisk μ Z R ≤ 1 / 128 := by
  have := risk_le_of_good (μ := μ) hR hZ hR01 hZ01 hgm h
  have hc : μ.real goodᶜ = 1 - μ.real good := by rw [measureReal_compl hgm, probReal_univ]
  unfold pairRisk; linarith

theorem risk_ge_of_event {R Z : Ω → ℝ} (hR : Measurable R) (hZ : Measurable Z)
    (hR01 : ∀ ω, R ω = 0 ∨ R ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1) {good S : Set Ω}
    (hgm : MeasurableSet good) (hSm : MeasurableSet S) (hmass : 1 - 1 / 128 ≤ μ.real good)
    (h : ∀ ω ∈ good ∩ S, R ω ≠ Z ω) : μ.real S - 1 / 128 ≤ pairRisk μ Z R := by
  have hr := risk_ge_of_bad (μ := μ) hR hZ hR01 hZ01 (hgm.inter hSm) h
  have hsub : S ⊆ (good ∩ S) ∪ goodᶜ := by
    intro ω hω
    by_cases hg : ω ∈ good
    · exact Or.inl ⟨hg, hω⟩
    · exact Or.inr hg
  have h1 := measureReal_mono hsub (μ := μ)
  have h2 := measureReal_union_le (μ := μ) (good ∩ S) goodᶜ
  have h3 : μ.real goodᶜ = 1 - μ.real good := by rw [measureReal_compl hgm, probReal_univ]
  unfold pairRisk; linarith

/-- Under fair independent bits, `PQ = 1`, `P = 1 ∧ Q = 0`, `P = 0 ∧ Q = 1` each have mass `1/4`
and `PQ = 0` has mass `3/4`. -/
theorem fair_masses {P Q : Ω → ℝ} (hX : FairBits μ P Q) :
    μ.real {ω | P ω * Q ω = 1} = 1 / 4 ∧ μ.real {ω | P ω * Q ω = 0} = 3 / 4 ∧
    μ.real {ω | P ω = 1 ∧ Q ω = 0} = 1 / 4 ∧ μ.real {ω | P ω = 0 ∧ Q ω = 1} = 1 / 4 := by
  have hc : {ω | P ω * Q ω = 1} = {ω | P ω = 1 ∧ Q ω = 1} := by
    ext ω; simp only [mem_ofPred_eq]
    rcases hX.P01 ω with h1 | h1 <;> rcases hX.Q01 ω with h2 | h2 <;> rw [h1, h2] <;> norm_num
  refine ⟨by rw [hc]; exact hX.pattern 1 1 (by norm_num) (by norm_num), hX.zero_mass,
    hX.pattern 1 0 (by norm_num) (by norm_num), hX.pattern 0 1 (by norm_num) (by norm_num)⟩

end
end MindFormal.A705SharedDescriptions
