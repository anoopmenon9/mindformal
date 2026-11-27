import MindFormal.Tools.A881NativeLaw.EmittedCount
set_option linter.style.header false

namespace MindFormal.A881NativeLaw
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

def emittedWrongPrefix (C W : ℕ → Set Ω) (width K : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range K, (emittedWrongTerm C W width k ω).toReal

omit mΩ in
/-- Identical finite response vectors give identical stopped prefix
counts, including a criterion reached before the end of the vector. -/
theorem emittedWrongPrefix_congr (C W D V : ℕ → Set Ω) (width K : ℕ) (ω : Ω)
    (hC : ∀ k < K, ω ∈ C k ↔ ω ∈ D k) (hW : ∀ k < K, ω ∈ W k ↔ ω ∈ V k) :
    emittedWrongPrefix C W width K ω = emittedWrongPrefix D V width K ω := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk : k < K := Finset.mem_range.mp hk
  have hf : ω ∈ criterionFinished C width k ↔ ω ∈ criterionFinished D width k := by
    constructor
    · rintro ⟨r, hr, hw, hc⟩
      exact ⟨r, hr, hw, fun j ↦ (hC _ (by have := j.isLt; omega)).mp (hc j)⟩
    · rintro ⟨r, hr, hw, hc⟩
      exact ⟨r, hr, hw, fun j ↦ (hC _ (by have := j.isLt; omega)).mpr (hc j)⟩
  simp only [emittedWrongTerm, hf, hW k hk]

omit mΩ in
theorem emittedWrongPrefix_bounds (C W : ℕ → Set Ω) (width K : ℕ) (ω : Ω) :
    emittedWrongPrefix C W width K ω ∈ Icc 0 (K : ℝ) := by
  have ht (k : ℕ) : (emittedWrongTerm C W width k ω).toReal ∈ Icc (0 : ℝ) 1 := by
    unfold emittedWrongTerm
    split_ifs <;> norm_num
  constructor
  · exact Finset.sum_nonneg fun k _ ↦ (ht k).1
  · have h := Finset.sum_le_sum (s := Finset.range K) (fun k _ ↦ (ht k).2)
    simpa only [emittedWrongPrefix, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] using h

omit mΩ in
/-- Exact decomposition of the same stopped count. Its criterion is not
restarted at `K`, and errors in the first `K` responses are retained. -/
theorem emitted_wrong_split (C W : ℕ → Set Ω) (width K : ℕ) (ω : Ω)
    (hf : emittedWrongTail C W width 0 ω ≠ ∞) :
    (emittedWrongTail C W width 0 ω).toReal = emittedWrongPrefix C W width K ω +
      (emittedWrongTail C W width K ω).toReal := by
  have he : (∑ k ∈ Finset.range K, emittedWrongTerm C W width k ω) +
      emittedWrongTail C W width K ω = emittedWrongTail C W width 0 ω := by
    simpa only [emittedWrongTail, Nat.zero_add, Nat.add_zero, Nat.add_comm] using
      (Summable.sum_add_tsum_nat_add' (f := fun k ↦ emittedWrongTerm C W width k ω)
        (k := K) ENNReal.summable)
  have hnot : (∑ k ∈ Finset.range K, emittedWrongTerm C W width k ω) +
      emittedWrongTail C W width K ω ≠ ∞ := by rwa [he]
  rw [ENNReal.add_ne_top] at hnot
  rw [← he, ENNReal.toReal_add hnot.1 hnot.2]
  congr 1
  exact ENNReal.toReal_sum fun k _ ↦ by unfold emittedWrongTerm; split_ifs <;> simp

theorem emittedWrongPrefix_integrable [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width K : ℕ) : Integrable (emittedWrongPrefix C W width K) μ := by
  have hm (k : ℕ) : Measurable (emittedWrongTerm C W width k) :=
    Measurable.ite
      (((𝒢.le _) _ (criterionFinished_measurable 𝒢 C hC width _)).compl.inter (hW _))
      measurable_const measurable_const
  apply (integrable_const (K : ℝ)).mono'
    ((Finset.measurable_sum (Finset.range K) fun k _ ↦
      (hm k).ennreal_toReal).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro ω
  change ‖emittedWrongPrefix C W width K ω‖ ≤ (K : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg (emittedWrongPrefix_bounds C W width K ω).1]
  exact (emittedWrongPrefix_bounds C W width K ω).2

/-- Prefix and total expectations differ by at most the derived tail
allowance, without dropping acquisition errors or resetting the streak. -/
theorem emitted_wrong_mean_interval [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width : ℕ) (hw : 0 < width) (p : ℝ≥0) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hstep : ∀ k S, MeasurableSet[𝒢 k] S →
      S ⊆ (criterionFinished C width k)ᶜ → (p : ℝ≥0∞) * μ S ≤ μ (S ∩ C k)) (m : ℕ) :
    (∫ ω, emittedWrongPrefix C W width (width * m) ω ∂μ) ≤
      (∫ ω, (emittedWrongTail C W width 0 ω).toReal ∂μ) ∧
    (∫ ω, (emittedWrongTail C W width 0 ω).toReal ∂μ) ≤
      (∫ ω, emittedWrongPrefix C W width (width * m) ω ∂μ) +
        (width : ℝ) * (1 - (p : ℝ) ^ width) ^ m / (p : ℝ) ^ width := by
  obtain ⟨hf, hi⟩ := emitted_wrong_integrable 𝒢 C W hC hW width hw p hp₀ hp₁ hstep
  have hprefix := emittedWrongPrefix_integrable (μ := μ) 𝒢 C W hC hW width (width * m)
  have he : (fun ω ↦ (emittedWrongTail C W width 0 ω).toReal) =ᵐ[μ]
      fun ω ↦ emittedWrongPrefix C W width (width * m) ω +
        (emittedWrongTail C W width (width * m) ω).toReal :=
    hf.mono fun ω h ↦ emitted_wrong_split C W width _ ω h
  have htail : Integrable (fun ω ↦ (emittedWrongTail C W width (width * m) ω).toReal) μ :=
    (hi.sub hprefix).congr (he.mono fun _ h ↦ by dsimp; linarith)
  have hint := integral_congr_ae he
  rw [integral_add hprefix htail] at hint
  have ht := emitted_wrong_tail_real 𝒢 C W hC hW width hw p hp₀ hp₁ hstep m
  have ht₀ : 0 ≤ ∫ ω, (emittedWrongTail C W width (width * m) ω).toReal ∂μ :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  constructor <;> linarith

end
end MindFormal.A881NativeLaw
