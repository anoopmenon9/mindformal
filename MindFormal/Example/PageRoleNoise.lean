import MindFormal.Example.PageRole
import MindFormal.Example.PageBankNoise
set_option linter.style.header false

/-! One global 132-row event and its derived restarted allowances. -/
namespace MindFormal.PageFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Parameters N)
  (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
  (H : ℝ≥0) (W : ConstructedWorld (mind P) B)

/-- The original own experiment's activity/relation-only global bill. -/
theorem billed_excursion_price {b : ℝ} (hb : 0 < b) (hH : 0 < H) :
    B.μ.real ((experimentWorld P B hB H W).ownExcursion billedRow
      (fun _ ↦ b) (fun _ ↦ 0) H) ≤
        2 * (N * N + N) * Real.exp (-(b ^ 2 / (2 * P.s ^ 2 * H))) := by
  have h := (experimentWorld P B hB H W).ownExcursion_probability (constantNoise P) billedRow
    (fun _ ↦ b) (fun _ ↦ hb) (isStoppingTime_const B.filtration (0 : ℝ≥0)) H hH
    (Eventually.of_forall fun _ ↦ by change (0 : ℝ≥0) + H ≤ H; simp)
  change B.μ.real _ ≤ ∑ d ∈ Finset.univ.filter
    (fun d : Billed N ↦ matrix P.s (billedRow d) ≠ 0),
      2 * Real.exp (-(b ^ 2 / (2 * loadNormSq (matrix P.s (billedRow d)) * H))) at h
  simpa only [billed_price P.s_pos] using h

/-- On the same global event, every billed original driver is bounded. -/
theorem billed_driver (b : ℝ) :
    ∀ᵐ ω ∂B.μ, ω ∉ (experimentWorld P B hB H W).ownExcursion billedRow
      (fun _ ↦ b) (fun _ ↦ 0) H → ∀ s ∈ Icc (0 : ℝ) H, ∀ d : Billed N,
        |((experimentWorld P B hB H W).supportHistory ω).driver s.toNNReal (billedRow d)| ≤ b := by
  filter_upwards [physicalBrownian_good_ae
    (experimentWorld P B hB H W).own.data.toPhysicalNoiseData] with ω hω hn s hs d
  have h := (experimentWorld P B hB H W).driver_of_no_excursion billedRow (fun _ ↦ b)
    hω hn (by simpa using hs) d
  simpa only [((experimentWorld P B hB H W).supportHistory ω).driver_zero,
    Pi.zero_apply, sub_zero] using h

end
end MindFormal.PageFamily

namespace MindFormal.PageRole
noncomputable section
open Set MeasureTheory ProbabilityTheory PageFamily Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] (π : Equiv.Perm (Fin 11))
  (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B)
  (W : ConstructedWorld (mind (parameters π)) B)

local notation "E" => experimentWorld (parameters π) B hB allEnd W

theorem noise_price :
    B.μ.real ((E).ownExcursion billedRow (fun _ ↦ noiseLevel) (fun _ ↦ 0) allEnd) ≤
      264 * Real.exp (-125000) := by
  have h := billed_excursion_price (parameters π) B hB allEnd W
    (by norm_num [noiseLevel] : 0 < noiseLevel) (by norm_num [allEnd, acquisitionEnd, queryLength])
  norm_num only [Nat.cast_ofNat] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  norm_num [noiseLevel, parameters, allEnd, acquisitionEnd, queryLength]

theorem noise_driver :
    ∀ᵐ ω ∂B.μ, ω ∉ (E).ownExcursion billedRow (fun _ ↦ noiseLevel) (fun _ ↦ 0) allEnd →
      ∀ s ∈ Icc (0 : ℝ) allEnd, ∀ d : Billed 11,
        |((E).supportHistory ω).driver s.toNNReal (billedRow d)| ≤ noiseLevel := by
  exact billed_driver (parameters π) B hB allEnd W noiseLevel

/-- A global allowance implies every restart allowance, including random
copy cuts; no additional event or value-noise term is required. -/
theorem restart_bound {f : ℝ → ℝ} {b H a s : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) H, |f t| ≤ b)
    (ha : a ∈ Icc (0 : ℝ) H) (hs : s ∈ Icc (0 : ℝ) H) : |f s - f a| ≤ 2 * b := by
  exact (abs_sub _ _).trans ((add_le_add (hf s hs) (hf a ha)).trans_eq (by ring))

end
end MindFormal.PageRole

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory

/-- The interface hold may be nonmeasurable. An outer measurable cover
gives a measurable success event and retains its full additive price. This
is a measure lemma; the role theorem computes its noise-price argument. -/
theorem certified_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (bad I : Set Ω) (P : Ω → Prop) {p ε : ℝ}
    (hb : μ.real bad ≤ p) (hI : μ.real Iᶜ ≤ ε)
    (hP : ∀ᵐ ω ∂μ, ω ∉ bad → ω ∈ I → P ω) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - p - ε ≤ μ.real good ∧
      ∀ ω ∈ good, P ω := by
  classical
  let failure := {ω | ¬ (ω ∉ bad → ω ∈ I → P ω)}
  have hf : μ failure = 0 := ae_iff.mp hP
  let cover := toMeasurable μ ((bad ∪ Iᶜ) ∪ failure)
  have hc : MeasurableSet cover := measurableSet_toMeasurable _ _
  have hm : μ.real cover ≤ p + ε := by
    rw [show μ.real cover = μ.real ((bad ∪ Iᶜ) ∪ failure) by
      exact congrArg ENNReal.toReal (measure_toMeasurable _)]
    have hu := measureReal_union_le (μ := μ) (bad ∪ Iᶜ) failure
    have hv := measureReal_union_le (μ := μ) bad Iᶜ
    have hz : μ.real failure = 0 := by simp [measureReal_def, hf]
    linarith
  refine ⟨coverᶜ, hc.compl, ?_, ?_⟩
  · have hh := probReal_add_probReal_compl (μ := μ) hc
    linarith
  · intro ω hω
    have hn : ω ∉ (bad ∪ Iᶜ) ∪ failure :=
      fun hw ↦ hω (subset_toMeasurable μ _ hw)
    have hb' : ω ∉ bad := fun hw ↦ hn (Or.inl (Or.inl hw))
    have hI' : ω ∈ I := by
      by_contra hh
      exact hn (Or.inl (Or.inr hh))
    have hp' : ω ∉ failure := fun hw ↦ hn (Or.inr hw)
    exact (not_not.mp hp') hb' hI'

end
end MindFormal.Page
