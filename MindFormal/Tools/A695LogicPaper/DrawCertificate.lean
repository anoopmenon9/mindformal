import MindFormal.Tools.A695LogicPaper.DrawCoupling

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {past : MeasurableSpace Ω} {Z : Ω → ℝ} {v : ℝ≥0}

/-- A successful joint certificate excludes the complete excursion failure
and the comparison ambiguity slab. Its conditional price is precisely the
same CRS.2 allowance, with no independence between those two events. -/
theorem conditional_certificate_price (hZ : HasLaw Z (gaussianReal 0 v) μ)
    (hv : v≠0) (hi : Indep (MeasurableSpace.comap Z inferInstance) past μ)
    (B : Set Ω) {b p : ℝ} (hb : 0 ≤ b)
    {A : Set Ω} (hA : MeasurableSet[past] A)
    (hbad : μ.real (A ∩ B) ≤ p*μ.real A) :
    μ.real (A ∩ (Bᶜ ∩ {ω | b < |Z ω|})ᶜ) ≤
      min 1 (p+2*b/Real.sqrt (2*Real.pi*v))*μ.real A := by
  have hslab : μ.real (A ∩ {ω | |Z ω| ≤ b}) ≤
      (2*b/Real.sqrt (2*Real.pi*v))*μ.real A := by
    have he : {ω | |Z ω| ≤ b}=Z ⁻¹' Icc (-b) b := by
      ext ω
      exact (abs_le : |Z ω| ≤ b ↔ -b ≤ Z ω ∧ Z ω ≤ b)
    rw [he,conditional_gaussian (mΩ := mΩ) (μ := μ) (past := past) (Z := Z)
      hZ hi hA measurableSet_Icc]
    exact mul_le_mul_of_nonneg_right (gaussian_slab hv hb) measureReal_nonneg
  have he : A ∩ (Bᶜ ∩ {ω | b < |Z ω|})ᶜ=
      (A ∩ B) ∪ (A ∩ {ω | |Z ω| ≤ b}) := by
    ext ω
    simp only [mem_inter_iff,mem_compl_iff,mem_ofPred_eq,mem_union,not_and_or,
      not_not,not_lt]
    tauto
  have hp : μ.real (A ∩ (Bᶜ ∩ {ω | b < |Z ω|})ᶜ) ≤
      (p+2*b/Real.sqrt (2*Real.pi*v))*μ.real A := by
    rw [he]
    exact (measureReal_union_le _ _).trans
      ((add_le_add hbad hslab).trans_eq (add_mul _ _ _).symm)
  by_cases hh : p+2*b/Real.sqrt (2*Real.pi*v) ≤ 1
  · simpa only [min_eq_right hh] using hp
  · rw [min_eq_left (le_of_not_ge hh),one_mul]
    exact measureReal_mono inter_subset_left

end
end MindFormal.A695LogicPaper.PrivatePaper
