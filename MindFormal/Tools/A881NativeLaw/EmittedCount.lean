import MindFormal.Tools.A881NativeLaw.StreakBounds
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option linter.style.header false

namespace MindFormal.A881NativeLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- A wrong event must be supplied by an emitted response. A missing
response need not be either correct or wrong. -/
def emittedWrongTerm (C W : ℕ → Set Ω) (width k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if ω ∉ criterionFinished C width k ∧ ω ∈ W k then 1 else 0

def emittedWrongTail (C W : ℕ → Set Ω) (width K : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, emittedWrongTerm C W width (K + k) ω

private theorem tsum_blocks (width : ℕ) (hw : 0 < width) (f : ℕ → ℝ≥0∞) :
    (∑' k, f k) = ∑' b : ℕ, ∑ j : Fin width, f (width * b + j.val) := by
  let : NeZero width := ⟨hw.ne'⟩
  calc
    _ = ∑' z : ℕ × Fin width, f (width * z.1 + z.2.val) := by
      simpa only [Nat.divModEquiv_symm_apply, Nat.mul_comm] using
        ((Nat.divModEquiv width).symm.tsum_eq f).symm
    _ = _ := by rw [ENNReal.tsum_prod']; simp only [tsum_fintype]

theorem criterion_finishes_ae [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (width : ℕ)
    (p : ℝ≥0) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hstep : ∀ k S, MeasurableSet[𝒢 k] S →
      S ⊆ (criterionFinished C width k)ᶜ → (p : ℝ≥0∞) * μ S ≤ μ (S ∩ C k)) :
    ∀ᵐ ω ∂μ, ∃ k, ω ∈ criterionFinished C width k := by
  let never := {ω | ¬ ∃ k, ω ∈ criterionFinished C width k}
  have hr₀ : 0 ≤ 1 - (p : ℝ) ^ width := sub_nonneg.mpr
    (pow_le_one₀ p.coe_nonneg (show (p : ℝ) ≤ 1 from hp₁))
  have hr₁ : 1 - (p : ℝ) ^ width < 1 := by
    have := pow_pos (show 0 < (p : ℝ) from hp₀) width
    linarith
  have hb (b : ℕ) : μ.real never ≤ (1 - (p : ℝ) ^ width) ^ b := by
    have hsub : never ⊆ (criterionFinished C width (width * b))ᶜ :=
      fun ω hω hf ↦ hω ⟨_, hf⟩
    exact (measureReal_mono hsub).trans
      (criterion_survival_geometric 𝒢 C hC width p hp₁ hstep b)
  have hz : μ.real never = 0 := le_antisymm
    (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
      (.of_forall hb)) (measureReal_nonneg)
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top μ never)).mp hz

theorem emittedWrongTail_measurable (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width K : ℕ) : Measurable (emittedWrongTail C W width K) := by
  apply Measurable.tsum
  intro k
  exact Measurable.ite
    (((𝒢.le _) _ (criterionFinished_measurable 𝒢 C hC width _)).compl.inter (hW _))
    measurable_const measurable_const

/-- The expected tail of the ACTUALLY wrong-event count, derived from
one-step conditional correctness. The first `K` choices, their errors
and their partly completed streak stay in the criterion predicate. -/
theorem emitted_wrong_tail_bound [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width : ℕ) (hw : 0 < width) (p : ℝ≥0) (hp₁ : p ≤ 1)
    (hstep : ∀ k S, MeasurableSet[𝒢 k] S →
      S ⊆ (criterionFinished C width k)ᶜ → (p : ℝ≥0∞) * μ S ≤ μ (S ∩ C k)) (m : ℕ) :
    (∫⁻ ω, emittedWrongTail C W width (width * m) ω ∂μ) ≤
      (width : ℝ≥0∞) * ((1 - p ^ width : ℝ≥0) : ℝ≥0∞) ^ m /
        (p : ℝ≥0∞) ^ width := by
  let r : ℝ≥0 := 1 - p ^ width
  have hq : p ^ width ≤ 1 := pow_le_one₀ zero_le hp₁
  have hden : 1 - (r : ℝ≥0∞) = (p : ℝ≥0∞) ^ width := by
    calc
      _ = ((1 - r : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_sub.symm
      _ = _ := by rw [show 1 - r = p ^ width from tsub_tsub_cancel_of_le hq, ENNReal.coe_pow]
  have hr : (r : ℝ) = 1 - (p : ℝ) ^ width := by
    simp only [r, NNReal.coe_sub hq, NNReal.coe_one, NNReal.coe_pow]
  have hF (k : ℕ) : MeasurableSet (criterionFinished C width k) :=
    (𝒢.le k) _ (criterionFinished_measurable 𝒢 C hC width k)
  have hterm (k : ℕ) : Measurable (emittedWrongTerm C W width k) :=
    Measurable.ite ((hF k).compl.inter (hW k)) measurable_const measurable_const
  have hbound (b : ℕ) (j : Fin width) :
      (∫⁻ ω, emittedWrongTerm C W width (width * m + (width * b + j.val)) ω ∂μ) ≤
        (r : ℝ≥0∞) ^ (m + b) := by
    have hsurv := criterion_survival_geometric 𝒢 C hC width p hp₁ hstep (m + b)
    have hsurv' : μ (criterionFinished C width (width * (m + b)))ᶜ ≤
        (r : ℝ≥0∞) ^ (m + b) := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.pow_ne_top ENNReal.coe_ne_top)).mp
      simpa only [Measure.real, ENNReal.toReal_pow, ENNReal.coe_toReal, hr] using hsurv
    calc
      _ ≤ ∫⁻ ω, (criterionFinished C width (width * (m + b)))ᶜ.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := by
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ criterionFinished C width (width * (m + b))
        · have ht : ω ∈ criterionFinished C width (width * m + (width * b + j.val)) :=
            criterionFinished_mono C width (by simp only [Nat.mul_add]; omega) hω
          simp [emittedWrongTerm, ht, hω]
        · simp only [Set.indicator_of_mem (Set.mem_compl hω)]
          unfold emittedWrongTerm
          split_ifs <;> simp
      _ = μ (criterionFinished C width (width * (m + b)))ᶜ := by
        rw [lintegral_indicator_const (hF _).compl, one_mul]
      _ ≤ _ := hsurv'
  calc
    _ = ∑' k, ∫⁻ ω, emittedWrongTerm C W width (width * m + k) ω ∂μ :=
      lintegral_tsum fun k ↦ (hterm _).aemeasurable
    _ = ∑' b : ℕ, ∑ j : Fin width,
        ∫⁻ ω, emittedWrongTerm C W width (width * m + (width * b + j.val)) ω ∂μ :=
      tsum_blocks width hw _
    _ ≤ ∑' b : ℕ, ∑ _j : Fin width, (r : ℝ≥0∞) ^ (m + b) :=
      ENNReal.tsum_le_tsum fun b ↦ Finset.sum_le_sum fun j _ ↦ hbound b j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add,
        ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hden, div_eq_mul_inv]
      rfl

/-- A positive uniform native one-step chance gives an integrable count
of emitted errors before completion. No error is imputed to absence. -/
theorem emitted_wrong_integrable [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width : ℕ) (hw : 0 < width) (p : ℝ≥0) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hstep : ∀ k S, MeasurableSet[𝒢 k] S →
      S ⊆ (criterionFinished C width k)ᶜ → (p : ℝ≥0∞) * μ S ≤ μ (S ∩ C k)) :
    (∀ᵐ ω ∂μ, emittedWrongTail C W width 0 ω ≠ ∞) ∧
      Integrable (fun ω ↦ (emittedWrongTail C W width 0 ω).toReal) μ := by
  have hm : AEMeasurable (emittedWrongTail C W width 0) μ :=
    (emittedWrongTail_measurable 𝒢 C W hC hW width 0).aemeasurable
  have hb := emitted_wrong_tail_bound 𝒢 C W hC hW width hw p hp₁ hstep 0
  have hpne : (p : ℝ≥0∞) ^ width ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp₀.ne')
  have hf : (∫⁻ ω, emittedWrongTail C W width 0 ω ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ hb
    exact ENNReal.div_ne_top (by finiteness) hpne
  exact ⟨(ae_lt_top' hm hf).mono fun _ h ↦ h.ne, integrable_toReal_of_lintegral_ne_top hm hf⟩

/-- Real expectation form of the same emitted-error bound. -/
theorem emitted_wrong_tail_real [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width : ℕ) (hw : 0 < width) (p : ℝ≥0) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hstep : ∀ k S, MeasurableSet[𝒢 k] S →
      S ⊆ (criterionFinished C width k)ᶜ → (p : ℝ≥0∞) * μ S ≤ μ (S ∩ C k)) (m : ℕ) :
    (∫ ω, (emittedWrongTail C W width (width * m) ω).toReal ∂μ) ≤
      (width : ℝ) * (1 - (p : ℝ) ^ width) ^ m / (p : ℝ) ^ width := by
  have hm : AEMeasurable (emittedWrongTail C W width (width * m)) μ :=
    (emittedWrongTail_measurable 𝒢 C W hC hW width _).aemeasurable
  have hb := emitted_wrong_tail_bound 𝒢 C W hC hW width hw p hp₁ hstep m
  have hpne : (p : ℝ≥0∞) ^ width ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp₀.ne')
  have hfinite : (width : ℝ≥0∞) * ((1 - p ^ width : ℝ≥0) : ℝ≥0∞) ^ m /
      (p : ℝ≥0∞) ^ width ≠ ∞ := ENNReal.div_ne_top (by finiteness) hpne
  rw [integral_toReal hm (ae_lt_top' hm (ne_top_of_le_ne_top hfinite hb))]
  have h := ENNReal.toReal_mono hfinite hb
  simpa only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_sub (pow_le_one₀ zero_le hp₁),
    NNReal.coe_one, NNReal.coe_pow] using h

end
end MindFormal.A881NativeLaw
