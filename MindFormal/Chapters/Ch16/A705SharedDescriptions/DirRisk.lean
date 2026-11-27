import MindFormal.Chapters.Ch16.A705SharedDescriptions.Transfer

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.29.38: squared risks of binary reads against `PQ` for fair independent bits: the four bit
patterns each have probability `1/4`; a read equal to the target on an event costs at most the
event's complement; a read wrong on an event costs at least that event's probability. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Fair independent bits. -/
structure FairBits (μ : Measure Ω) (P Q : Ω → ℝ) : Prop where
  P_meas : Measurable P
  Q_meas : Measurable Q
  P01 : ∀ ω, P ω = 0 ∨ P ω = 1
  Q01 : ∀ ω, Q ω = 0 ∨ Q ω = 1
  indep : IndepFun P Q μ
  P_half : μ.real {ω | P ω = 1} = 1 / 2
  Q_half : μ.real {ω | Q ω = 1} = 1 / 2

namespace FairBits
variable {P Q : Ω → ℝ} (h : FairBits μ P Q)
include h

theorem pattern (p q : ℝ) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) :
    μ.real {ω | P ω = p ∧ Q ω = q} = 1 / 4 := by
  have hP : μ.real {ω | P ω = p} = 1 / 2 := by
    rcases hp with rfl | rfl
    · have hc : {ω | P ω = 0} = {ω | P ω = 1}ᶜ := by
        ext ω; rcases h.P01 ω with h0 | h0 <;> simp [h0]
      have hm : MeasurableSet {ω | P ω = 1} := h.P_meas (measurableSet_singleton 1)
      rw [hc, measureReal_compl hm, probReal_univ, h.P_half]
      norm_num
    · exact h.P_half
  have hQ : μ.real {ω | Q ω = q} = 1 / 2 := by
    rcases hq with rfl | rfl
    · have hc : {ω | Q ω = 0} = {ω | Q ω = 1}ᶜ := by
        ext ω; rcases h.Q01 ω with h0 | h0 <;> simp [h0]
      have hm : MeasurableSet {ω | Q ω = 1} := h.Q_meas (measurableSet_singleton 1)
      rw [hc, measureReal_compl hm, probReal_univ, h.Q_half]
      norm_num
    · exact h.Q_half
  have hi := h.indep.measure_inter_preimage_eq_mul {p} {q} (measurableSet_singleton p)
    (measurableSet_singleton q)
  have he : {ω | P ω = p ∧ Q ω = q} = P ⁻¹' {p} ∩ Q ⁻¹' {q} := by ext ω; simp
  rw [he, measureReal_def, hi, ENNReal.toReal_mul]
  change μ.real (P ⁻¹' {p}) * μ.real (Q ⁻¹' {q}) = _
  rw [show P ⁻¹' {p} = {ω | P ω = p} by ext; simp, show Q ⁻¹' {q} = {ω | Q ω = q} by ext; simp,
    hP, hQ]
  norm_num

omit [IsProbabilityMeasure μ] in
theorem meas_pattern (p q : ℝ) : MeasurableSet {ω | P ω = p ∧ Q ω = q} :=
  (h.P_meas (measurableSet_singleton p)).inter (h.Q_meas (measurableSet_singleton q))

omit [IsProbabilityMeasure μ] in
theorem PQ01 (ω : Ω) : P ω * Q ω = 0 ∨ P ω * Q ω = 1 := by
  rcases h.P01 ω with h1 | h1 <;> rcases h.Q01 ω with h2 | h2 <;> simp [h1, h2]

/-- `PQ = 0` has probability `3/4`. -/
theorem zero_mass : μ.real {ω | P ω * Q ω = 0} = 3 / 4 := by
  have hc : {ω | P ω * Q ω = 0} = {ω | P ω = 1 ∧ Q ω = 1}ᶜ := by
    ext ω
    rcases h.P01 ω with h1 | h1 <;> rcases h.Q01 ω with h2 | h2 <;> simp [h1, h2]
  rw [hc, measureReal_compl (h.meas_pattern 1 1), probReal_univ, h.pattern 1 1 (by norm_num) (by norm_num)]
  norm_num

end FairBits

/-- A binary read equal to its binary target on a measurable event costs at most its complement. -/
theorem risk_le_of_good {R Z : Ω → ℝ} (hR : Measurable R) (hZ : Measurable Z)
    (hR01 : ∀ ω, R ω = 0 ∨ R ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1) {G : Set Ω}
    (hG : MeasurableSet G) (hgood : ∀ ω ∈ G, R ω = Z ω) :
    ∫ ω, (Z ω - R ω) ^ 2 ∂μ ≤ μ.real Gᶜ := by
  have h01 : ∀ ω, R ω ∈ Icc (0 : ℝ) 1 ∧ Z ω ∈ Icc (0 : ℝ) 1 ∧ Z ω ∈ Icc (0 : ℝ) 1 := by
    intro ω
    have hr : R ω ∈ Icc (0 : ℝ) 1 := by rcases hR01 ω with h | h <;> rw [h] <;> norm_num
    have hz : Z ω ∈ Icc (0 : ℝ) 1 := by rcases hZ01 ω with h | h <;> rw [h] <;> norm_num
    exact ⟨hr, hz, hz⟩
  have hT := read_loss_transfer (μ := μ) hR hZ hZ h01 hG le_rfl
    (fun ω hω ↦ by rw [hgood ω hω, sub_self, abs_zero])
  have hzero : ∫ ω, (Z ω - Z ω) ^ 2 ∂μ = 0 := by simp
  have hsq : ∫ ω, (Z ω - R ω) ^ 2 ∂μ = ∫ ω, (R ω - Z ω) ^ 2 ∂μ := by
    congr 1; funext ω; ring
  rw [hsq]; linarith

/-- A binary read wrong on a measurable event costs at least that event's probability. -/
theorem risk_ge_of_bad {R Z : Ω → ℝ} (hR : Measurable R) (hZ : Measurable Z)
    (hR01 : ∀ ω, R ω = 0 ∨ R ω = 1) (hZ01 : ∀ ω, Z ω = 0 ∨ Z ω = 1) {S : Set Ω}
    (hS : MeasurableSet S) (hbad : ∀ ω ∈ S, R ω ≠ Z ω) :
    μ.real S ≤ ∫ ω, (Z ω - R ω) ^ 2 ∂μ := by
  have hm : Measurable fun ω ↦ (Z ω - R ω) ^ 2 := (hZ.sub hR).pow_const 2
  have hb : ∀ ω, (Z ω - R ω) ^ 2 ≤ 1 := by
    intro ω; rcases hR01 ω with h1 | h1 <;> rcases hZ01 ω with h2 | h2 <;> simp [h1, h2]
  have hint : Integrable (fun ω ↦ (Z ω - R ω) ^ 2) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb ω)
  have hind : S.indicator (fun _ ↦ (1 : ℝ)) ≤ fun ω ↦ (Z ω - R ω) ^ 2 := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have hne := hbad ω hω
      rcases hR01 ω with h1 | h1 <;> rcases hZ01 ω with h2 | h2 <;> simp_all
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  calc μ.real S = ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := integral_mono ((integrable_const 1).indicator hS) hint hind

end
end MindFormal.A705SharedDescriptions
