import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {H : Type*} [MeasurableSpace H]

/-- Iteration of complete-history kernels. A state may contain the full
received history, innovations, initial information and native action past. -/
def historyDistribution (initial : Measure H) (K : ℕ → Kernel H H) : ℕ → Measure H
  | 0 => initial
  | n + 1 => K n ∘ₘ historyDistribution initial K n

instance historyDistribution_probability (initial : Measure H) [IsProbabilityMeasure initial]
    (K : ℕ → Kernel H H) [∀ n, IsMarkovKernel (K n)] (n : ℕ) :
    IsProbabilityMeasure (historyDistribution initial K n) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure initial›
  | succ n ih =>
    let := ih
    change IsProbabilityMeasure (K n ∘ₘ historyDistribution initial K n)
    infer_instance

/-- Iteration preserves the common noninformative subkernel. The common
history mass is constructed here, not assumed as a coupling hypothesis. -/
theorem historyDistribution_domination (initial : Measure H) (Q K : ℕ → Kernel H H)
    (dom : ∀ n h, Q n h ≤ K n h) (n : ℕ) :
    historyDistribution initial Q n ≤ historyDistribution initial K n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    apply Measure.le_iff.mpr
    intro S hS
    simp only [historyDistribution, Measure.bind_apply hS (Kernel.aemeasurable _)]
    exact (lintegral_mono (fun h ↦ dom n h S)).trans (lintegral_mono' ih (fun _ ↦ le_rfl))

theorem historyDistribution_common_mass (initial : Measure H) [IsProbabilityMeasure initial]
    (Q : ℕ → Kernel H H) (q : ℝ≥0∞)
    (hazard : ∀ n h, q ≤ Q n h univ) (n : ℕ) :
    q ^ n ≤ historyDistribution initial Q n univ := by
  induction n with
  | zero => simp [historyDistribution]
  | succ n ih =>
    change q ^ (n + 1) ≤ (Q n ∘ₘ historyDistribution initial Q n) univ
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    calc
      _ = q * q ^ n := by rw [pow_succ']
      _ ≤ q * historyDistribution initial Q n univ := mul_le_mul_of_nonneg_left ih bot_le
      _ = ∫⁻ _h, q ∂historyDistribution initial Q n := by simp only [lintegral_const]
      _ ≤ _ := lintegral_mono (hazard n)

/-- Equal-prior error of any randomized reader. Its probability of choosing
alternative one is allowed to depend on the entire observed history. -/
def evidenceError (μ0 μ1 : Measure H) (reader : H → ℝ≥0∞) : ℝ :=
  ((∫⁻ h, reader h ∂μ0) + ∫⁻ h, 1 - reader h ∂μ1).toReal / 2

theorem common_measure_reader_lower (μ0 μ1 ρ : Measure H)
    [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    (h0 : ρ ≤ μ0) (h1 : ρ ≤ μ1)
    (reader : H → ℝ≥0∞) (hr : Measurable reader) (hreader : ∀ h, reader h ≤ 1) :
    (ρ univ).toReal / 2 ≤ evidenceError μ0 μ1 reader := by
  have hsum : ρ univ ≤ (∫⁻ h, reader h ∂μ0) + ∫⁻ h, 1 - reader h ∂μ1 := by
    calc
      _ = ∫⁻ _h, (1 : ℝ≥0∞) ∂ρ := by simp
      _ = ∫⁻ h, reader h + (1 - reader h) ∂ρ := by
        congr 1
        funext h
        exact (add_tsub_cancel_of_le (hreader h)).symm
      _ = (∫⁻ h, reader h ∂ρ) + ∫⁻ h, 1 - reader h ∂ρ :=
        lintegral_add_right _ (measurable_const.sub hr)
      _ ≤ _ := add_le_add (lintegral_mono' h0 (fun _ ↦ le_rfl)) (lintegral_mono' h1 (fun _ ↦ le_rfl))
  have hi0 : (∫⁻ h, reader h ∂μ0) ≤ 1 := by
    calc _ ≤ ∫⁻ _h, (1 : ℝ≥0∞) ∂μ0 := lintegral_mono hreader
         _ = _ := by simp
  have hi1 : (∫⁻ h, 1 - reader h ∂μ1) ≤ 1 := by
    calc _ ≤ ∫⁻ _h, (1 : ℝ≥0∞) ∂μ1 := lintegral_mono (fun _ ↦ tsub_le_self)
         _ = _ := by simp
  have hfinite : (∫⁻ h, reader h ∂μ0) + ∫⁻ h, 1 - reader h ∂μ1 ≠ ∞ :=
    ne_of_lt ((add_le_add hi0 hi1).trans_lt (by norm_num))
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfinite hsum) (by norm_num)

/-- CC9.9's lower bound follows from primitive matching complete-past
kernels and the bounded informative hazard, before any reader is selected. -/
theorem conditional_history_evidence (initial : Measure H) [IsProbabilityMeasure initial]
    (K0 K1 Q : ℕ → Kernel H H) [∀ n, IsMarkovKernel (K0 n)]
    [∀ n, IsMarkovKernel (K1 n)] {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (common0 : ∀ n h, Q n h ≤ K0 n h) (common1 : ∀ n h, Q n h ≤ K1 n h)
    (hazard : ∀ n h, ENNReal.ofReal (1 - p) ≤ Q n h univ)
    (n : ℕ) (reader : H → ℝ≥0∞) (hr : Measurable reader) (hreader : ∀ h, reader h ≤ 1) :
    (1 - p) ^ n / 2 ≤ evidenceError
      (historyDistribution initial K0 n) (historyDistribution initial K1 n) reader := by
  have hm := historyDistribution_common_mass initial Q (ENNReal.ofReal (1 - p)) hazard n
  have hd0 := historyDistribution_domination initial Q K0 common0 n
  have hd1 := historyDistribution_domination initial Q K1 common1 n
  have hf : historyDistribution initial Q n univ ≠ ∞ :=
    ne_of_lt ((hd0 univ).trans_lt (by simp))
  have hreal := ENNReal.toReal_mono hf hm
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)] at hreal
  exact (div_le_div_of_nonneg_right hreal (by norm_num)).trans
    (common_measure_reader_lower _ _ _ hd0 hd1 reader hr hreader)

end
end MindFormal.A695LearningValue
