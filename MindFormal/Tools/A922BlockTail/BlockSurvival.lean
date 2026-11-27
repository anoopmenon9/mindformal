import MindFormal.Tools.A881NativeLaw.StoppedMean
set_option linter.style.header false

/-! The stopping tail at a block chance. The only input is that, from the
unresolved histories at every block start, the next `width` choices
complete the criterion with chance at least `q`; no per-choice bound is used.
Survival, completion, the emitted-error tail, its integrability and the
stopped mean then follow exactly as at `p ^ width`. -/

namespace MindFormal.A922BlockTail
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter A881NativeLaw
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The block chance at every block start, on the unresolved histories. -/
def BlockChance (μ : Measure Ω) (C : ℕ → Set Ω) (width : ℕ) (q : ℝ≥0) : Prop :=
  ∀ j, (q : ℝ≥0∞) * μ (criterionFinished C width (width * j))ᶜ ≤
    μ ((criterionFinished C width (width * j))ᶜ ∩
      criterionFinished C width (width * j + width))

theorem block_survival_step [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (width : ℕ) (q : ℝ≥0)
    (hb : BlockChance μ C width q) (j : ℕ) :
    μ.real (criterionFinished C width (width * (j + 1)))ᶜ ≤
      (1 - (q : ℝ)) * μ.real (criterionFinished C width (width * j))ᶜ := by
  let F := criterionFinished C width
  have hF (k : ℕ) : MeasurableSet (F k) :=
    (𝒢.le k) _ (criterionFinished_measurable 𝒢 C hC width k)
  have hsucc : width * (j + 1) = width * j + width := by ring
  have hb' := ENNReal.toReal_mono (measure_ne_top μ _) (hb j)
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal] at hb'
  change (q : ℝ) * μ.real (F (width * j))ᶜ ≤
    μ.real ((F (width * j))ᶜ ∩ F (width * j + width)) at hb'
  have hd := measureReal_inter_add_sdiff (μ := μ) (s := (F (width * j))ᶜ) (hF (width * j + width))
  have he : (F (width * j))ᶜ \ F (width * j + width) = (F (width * j + width))ᶜ := by
    ext ω
    constructor
    · exact fun h ↦ h.2
    · intro h
      exact ⟨fun hs ↦ h ((criterionFinished_mono C width (by omega)) hs), h⟩
  rw [he] at hd
  change μ.real (F (width * (j + 1)))ᶜ ≤ (1 - (q : ℝ)) * μ.real (F (width * j))ᶜ
  rw [hsucc]
  linarith

theorem block_survival_geometric [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (width : ℕ) (q : ℝ≥0) (hq : q ≤ 1)
    (hb : BlockChance μ C width q) (m : ℕ) :
    μ.real (criterionFinished C width (width * m))ᶜ ≤ (1 - (q : ℝ)) ^ m := by
  have hr : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr (by exact_mod_cast hq)
  induction m with
  | zero => simpa only [Nat.mul_zero, pow_zero] using measureReal_le_one
  | succ m ih =>
    calc
      _ ≤ (1 - (q : ℝ)) * μ.real (criterionFinished C width (width * m))ᶜ :=
        block_survival_step 𝒢 C hC width q hb m
      _ ≤ (1 - (q : ℝ)) * (1 - (q : ℝ)) ^ m := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [pow_succ]; ring

theorem block_finishes_ae [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (width : ℕ) (q : ℝ≥0)
    (hq₀ : 0 < q) (hq : q ≤ 1) (hb : BlockChance μ C width q) :
    ∀ᵐ ω ∂μ, ∃ k, ω ∈ criterionFinished C width k := by
  let never := {ω | ¬ ∃ k, ω ∈ criterionFinished C width k}
  have hr₀ : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr (by exact_mod_cast hq)
  have hr₁ : 1 - (q : ℝ) < 1 := by have : (0 : ℝ) < q := hq₀; linarith
  have hm (m : ℕ) : μ.real never ≤ (1 - (q : ℝ)) ^ m := by
    have hsub : never ⊆ (criterionFinished C width (width * m))ᶜ :=
      fun ω hω hf ↦ hω ⟨_, hf⟩
    exact (measureReal_mono hsub).trans (block_survival_geometric 𝒢 C hC width q hq hb m)
  have hz : μ.real never = 0 := le_antisymm
    (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁) (.of_forall hm))
    measureReal_nonneg
  rw [ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top μ never)).mp hz

omit mΩ in
theorem tsum_in_blocks (width : ℕ) (hw : 0 < width) (f : ℕ → ℝ≥0∞) :
    (∑' k, f k) = ∑' b : ℕ, ∑ j : Fin width, f (width * b + j.val) := by
  let : NeZero width := ⟨hw.ne'⟩
  calc
    _ = ∑' z : ℕ × Fin width, f (width * z.1 + z.2.val) := by
      simpa only [Nat.divModEquiv_symm_apply, Nat.mul_comm] using
        ((Nat.divModEquiv width).symm.tsum_eq f).symm
    _ = _ := by rw [ENNReal.tsum_prod']; simp only [tsum_fintype]

/-- The expected emitted errors after `width * m` choices, at the block
chance: at most `width (1 - q)^m / q`. -/
theorem block_wrong_tail_bound [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width : ℕ) (hw : 0 < width) (q : ℝ≥0) (hq : q ≤ 1)
    (hb : BlockChance μ C width q) (m : ℕ) :
    (∫⁻ ω, emittedWrongTail C W width (width * m) ω ∂μ) ≤
      (width : ℝ≥0∞) * ((1 - q : ℝ≥0) : ℝ≥0∞) ^ m / (q : ℝ≥0∞) := by
  let r : ℝ≥0 := 1 - q
  have hden : 1 - (r : ℝ≥0∞) = (q : ℝ≥0∞) := by
    calc
      _ = ((1 - r : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_sub.symm
      _ = _ := by rw [show 1 - r = q from tsub_tsub_cancel_of_le hq]
  have hr : (r : ℝ) = 1 - (q : ℝ) := by
    simp only [r, NNReal.coe_sub hq, NNReal.coe_one]
  have hF (k : ℕ) : MeasurableSet (criterionFinished C width k) :=
    (𝒢.le k) _ (criterionFinished_measurable 𝒢 C hC width k)
  have hterm (k : ℕ) : Measurable (emittedWrongTerm C W width k) :=
    Measurable.ite ((hF k).compl.inter (hW k)) measurable_const measurable_const
  have hbound (b : ℕ) (j : Fin width) :
      (∫⁻ ω, emittedWrongTerm C W width (width * m + (width * b + j.val)) ω ∂μ) ≤
        (r : ℝ≥0∞) ^ (m + b) := by
    have hsurv := block_survival_geometric 𝒢 C hC width q hq hb (m + b)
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
      tsum_in_blocks width hw _
    _ ≤ ∑' b : ℕ, ∑ _j : Fin width, (r : ℝ≥0∞) ^ (m + b) :=
      ENNReal.tsum_le_tsum fun b ↦ Finset.sum_le_sum fun j _ ↦ hbound b j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add,
        ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hden, div_eq_mul_inv]
      rfl

theorem block_wrong_integrable [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width : ℕ) (hw : 0 < width) (q : ℝ≥0) (hq₀ : 0 < q) (hq : q ≤ 1)
    (hb : BlockChance μ C width q) :
    (∀ᵐ ω ∂μ, emittedWrongTail C W width 0 ω ≠ ∞) ∧
      Integrable (fun ω ↦ (emittedWrongTail C W width 0 ω).toReal) μ := by
  have hm : AEMeasurable (emittedWrongTail C W width 0) μ :=
    (emittedWrongTail_measurable 𝒢 C W hC hW width 0).aemeasurable
  have hbd := block_wrong_tail_bound 𝒢 C W hC hW width hw q hq hb 0
  have hqne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq₀.ne'
  have hf : (∫⁻ ω, emittedWrongTail C W width 0 ω ∂μ) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ hbd
    exact ENNReal.div_ne_top (by finiteness) hqne
  exact ⟨(ae_lt_top' hm hf).mono fun _ h ↦ h.ne, integrable_toReal_of_lintegral_ne_top hm hf⟩

theorem block_wrong_tail_real [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width : ℕ) (hw : 0 < width) (q : ℝ≥0) (hq₀ : 0 < q) (hq : q ≤ 1)
    (hb : BlockChance μ C width q) (m : ℕ) :
    (∫ ω, (emittedWrongTail C W width (width * m) ω).toReal ∂μ) ≤
      (width : ℝ) * (1 - (q : ℝ)) ^ m / (q : ℝ) := by
  have hm : AEMeasurable (emittedWrongTail C W width (width * m)) μ :=
    (emittedWrongTail_measurable 𝒢 C W hC hW width _).aemeasurable
  have hbd := block_wrong_tail_bound 𝒢 C W hC hW width hw q hq hb m
  have hqne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq₀.ne'
  have hfinite : (width : ℝ≥0∞) * ((1 - q : ℝ≥0) : ℝ≥0∞) ^ m / (q : ℝ≥0∞) ≠ ∞ :=
    ENNReal.div_ne_top (by finiteness) hqne
  rw [integral_toReal hm (ae_lt_top' hm (ne_top_of_le_ne_top hfinite hbd))]
  have h := ENNReal.toReal_mono hfinite hbd
  simpa only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_sub hq, NNReal.coe_one] using h

/-- Prefix and total expectations differ by at most the block tail. -/
theorem block_wrong_mean_interval [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (C W : ℕ → Set Ω)
    (hC : ∀ k, MeasurableSet[𝒢 (k + 1)] (C k)) (hW : ∀ k, MeasurableSet (W k))
    (width : ℕ) (hw : 0 < width) (q : ℝ≥0) (hq₀ : 0 < q) (hq : q ≤ 1)
    (hb : BlockChance μ C width q) (m : ℕ) :
    (∫ ω, emittedWrongPrefix C W width (width * m) ω ∂μ) ≤
      (∫ ω, (emittedWrongTail C W width 0 ω).toReal ∂μ) ∧
    (∫ ω, (emittedWrongTail C W width 0 ω).toReal ∂μ) ≤
      (∫ ω, emittedWrongPrefix C W width (width * m) ω ∂μ) +
        (width : ℝ) * (1 - (q : ℝ)) ^ m / (q : ℝ) := by
  obtain ⟨hf, hi⟩ := block_wrong_integrable 𝒢 C W hC hW width hw q hq₀ hq hb
  have hprefix := emittedWrongPrefix_integrable (μ := μ) 𝒢 C W hC hW width (width * m)
  have he : (fun ω ↦ (emittedWrongTail C W width 0 ω).toReal) =ᵐ[μ]
      fun ω ↦ emittedWrongPrefix C W width (width * m) ω +
        (emittedWrongTail C W width (width * m) ω).toReal :=
    hf.mono fun ω h ↦ emitted_wrong_split C W width _ ω h
  have htail : Integrable (fun ω ↦ (emittedWrongTail C W width (width * m) ω).toReal) μ :=
    (hi.sub hprefix).congr (he.mono fun _ h ↦ by dsimp; linarith)
  have hint := integral_congr_ae he
  rw [integral_add hprefix htail] at hint
  have ht := block_wrong_tail_real 𝒢 C W hC hW width hw q hq₀ hq hb m
  have ht₀ : 0 ≤ ∫ ω, (emittedWrongTail C W width (width * m) ω).toReal ∂μ :=
    integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  constructor <;> linarith

end
end MindFormal.A922BlockTail
