import MindFormal.Tools.A699Shared.ConditionalLabels
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]

/-- Label disagreement for independent continuations of a fixed history. -/
def labelD (p q : I → ℝ) : ℝ := 1-∑ i, p i*q i

/-- Excess over the two repeated-view baselines, on that same history. -/
def labelX (p q : I → ℝ) : ℝ := (∑ i, (p i-q i)^2)/2

theorem labelD_bounds {p q : I → ℝ} (hp : IsLabelMass p) (hq : IsLabelMass q) :
    labelD p q ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ∑ i, p i*q i := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (hq.1 i)
  have h1 : ∑ i, p i*q i ≤ ∑ i, p i := Finset.sum_le_sum fun i _ ↦ by
    nlinarith [hp.1 i,hq.le_one i]
  rw [hp.2] at h1
  constructor <;> dsimp [labelD] <;> linarith

theorem labelX_bounds {p q : I → ℝ} (hp : IsLabelMass p) (hq : IsLabelMass q) :
    labelX p q ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ∑ i, (p i-q i)^2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have h1 : ∑ i, (p i-q i)^2 ≤ ∑ i, (p i+q i) := Finset.sum_le_sum fun i _ ↦ by
    have hp2 : (p i)^2 ≤ p i := by nlinarith [hp.1 i,hp.le_one i]
    have hq2 : (q i)^2 ≤ q i := by nlinarith [hq.1 i,hq.le_one i]
    nlinarith [mul_nonneg (hp.1 i) (hq.1 i)]
  rw [Finset.sum_add_distrib,hp.2,hq.2] at h1
  constructor <;> dsimp [labelX] <;> linarith

theorem labelX_excess (p q : I → ℝ) :
    labelX p q = labelD p q-(labelD p p+labelD q q)/2 := by
  dsimp [labelX,labelD]
  have h : ∑ i, (p i-q i)^2 = ∑ i, p i*p i + ∑ i, q i*q i - 2*∑ i, p i*q i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  ring

/-- Average over a successful preparation, after pairing future records
conditionally on each complete history. -/
def historyMean (μ : Measure Ω) (A : Set Ω) (f : Ω → ℝ) : ℝ :=
  (∫ ω in A, f ω ∂μ)/μ.real A

theorem historyMean_le (μ : Measure Ω) [IsFiniteMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) (hpos : 0 < μ.real A) {f : Ω → ℝ}
    (hf : IntegrableOn f A μ) {b : ℝ} (h : ∀ᵐ ω ∂μ, ω ∈ A → f ω ≤ b) :
    historyMean μ A f ≤ b := by
  apply (div_le_iff₀ hpos).mpr
  have hi := setIntegral_mono_on_ae hf (integrable_const b) hA h
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using hi

theorem le_historyMean (μ : Measure Ω) [IsFiniteMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) (hpos : 0 < μ.real A) {f : Ω → ℝ}
    (hf : IntegrableOn f A μ) {b : ℝ} (h : ∀ᵐ ω ∂μ, ω ∈ A → b ≤ f ω) :
    b ≤ historyMean μ A f := by
  apply (le_div_iff₀ hpos).mpr
  have hi := setIntegral_mono_on_ae (integrable_const b) hf hA h
  simpa only [setIntegral_const,smul_eq_mul,mul_comm] using hi

theorem labelScores_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    {p q : Ω → I → ℝ} (hp : ∀ i, Measurable fun ω ↦ p ω i)
    (hq : ∀ i, Measurable fun ω ↦ q ω i)
    (hmass : ∀ᵐ ω ∂μ, IsLabelMass (p ω) ∧ IsLabelMass (q ω)) :
    Integrable (fun ω ↦ labelD (p ω) (q ω)) μ ∧
      Integrable (fun ω ↦ labelX (p ω) (q ω)) μ := by
  have hd : Measurable fun ω ↦ labelD (p ω) (q ω) :=
    measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ (hp i).mul (hq i))
  have hx : Measurable fun ω ↦ labelX (p ω) (q ω) :=
    (Finset.measurable_sum _ fun i _ ↦ ((hp i).sub (hq i)).pow_const 2).div_const 2
  constructor
  · apply (integrable_const (1 : ℝ)).mono' hd.aestronglyMeasurable
    filter_upwards [hmass] with ω hω
    have h := labelD_bounds hω.1 hω.2
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  · apply (integrable_const (1 : ℝ)).mono' hx.aestronglyMeasurable
    filter_upwards [hmass] with ω hω
    have h := labelX_bounds hω.1 hω.2
    simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

/-- The protected-label comparison is averaged only after taking the
product of each history's two conditional laws. Both disagreement and
excess bounds therefore retain arbitrary dependence in the preparation. -/
theorem paired_history_bounds (μ : Measure Ω) [IsFiniteMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) (hpos : 0 < μ.real A) {p q : Ω → I → ℝ}
    (hp : ∀ i, Measurable fun ω ↦ p ω i) (hq : ∀ i, Measurable fun ω ↦ q ω i)
    (hmass : ∀ᵐ ω ∂μ, IsLabelMass (p ω) ∧ IsLabelMass (q ω))
    {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (i j : I)
    (hconf : ∀ᵐ ω ∂μ, ω ∈ A → 1 - ε ≤ p ω i ∧ 1 - ε ≤ q ω j) :
    (i ≠ j → 1-2*ε ≤ historyMean μ A (fun ω ↦ labelD (p ω) (q ω)) ∧
      (1-2*ε)^2 ≤ historyMean μ A (fun ω ↦ labelX (p ω) (q ω))) ∧
    (i = j → historyMean μ A (fun ω ↦ labelD (p ω) (q ω)) ≤ 2*ε ∧
      historyMean μ A (fun ω ↦ labelX (p ω) (q ω)) ≤ 8*ε^2) := by
  obtain ⟨hd,hx⟩ := labelScores_integrable μ hp hq hmass
  constructor
  · intro hij
    constructor
    · apply le_historyMean μ hA hpos hd.integrableOn
      filter_upwards [hmass,hconf] with ω hm hc hω
      exact (protected_label_bounds hm.1 hm.2 i j (hc hω).1 (hc hω).2).1 hij
    · apply le_historyMean μ hA hpos hx.integrableOn
      filter_upwards [hmass,hconf] with ω hm hc hω
      exact (protected_excess_bounds hm.1 hm.2 hε hε2 i j (hc hω).1 (hc hω).2).1 hij
  · intro hij
    constructor
    · apply historyMean_le μ hA hpos hd.integrableOn
      filter_upwards [hmass,hconf] with ω hm hc hω
      exact (protected_label_bounds hm.1 hm.2 i j (hc hω).1 (hc hω).2).2 hij
    · apply historyMean_le μ hA hpos hx.integrableOn
      filter_upwards [hmass,hconf] with ω hm hc hω
      exact (protected_excess_bounds hm.1 hm.2 hε hε2 i j (hc hω).1 (hc hω).2).2 hij

end
end MindFormal.A699Shared
