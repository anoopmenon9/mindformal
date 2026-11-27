import MindFormal.Tools.A695LogicPaper.DrawGaussian
import Mathlib.Probability.Independence.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {past : MeasurableSpace Ω} {Z : Ω → ℝ} {v : ℝ≥0}

omit [IsProbabilityMeasure μ] in
/-- Independence of the comparison from the complete entering information
gives its distribution on every event known at entry. -/
theorem conditional_gaussian (hZ : HasLaw Z (gaussianReal 0 v) μ)
    (hi : Indep (MeasurableSpace.comap Z inferInstance) past μ)
    {A : Set Ω} (hA : MeasurableSet[past] A) {S : Set ℝ} (hS : MeasurableSet S) :
    μ.real (A ∩ Z ⁻¹' S)=(gaussianReal 0 v).real S*μ.real A := by
  have he := (hi.indepSet_of_measurableSet
    (show MeasurableSet[MeasurableSpace.comap Z inferInstance] (Z ⁻¹' S) from
      ⟨S,hS,rfl⟩) hA).measure_inter_eq_mul
  have hr := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_mul,← Measure.real_def] at hr
  rw [inter_comm]
  rw [hr]
  congr 1
  exact hZ.measureReal_eq hS

omit [IsProbabilityMeasure μ] in
theorem conditional_fair (hZ : HasLaw Z (gaussianReal 0 v) μ) (hv : v ≠ 0)
    (hi : Indep (MeasurableSpace.comap Z inferInstance) past μ)
    {A : Set Ω} (hA : MeasurableSet[past] A) :
    μ.real (A ∩ {ω | 0<Z ω})=(1/2)*μ.real A := by
  have he := conditional_gaussian (mΩ := mΩ) (μ := μ) (past := past) (Z := Z)
    hZ hi hA measurableSet_Ioi (S := Ioi 0)
  have hs : (gaussianReal 0 v).real (Ioi 0)=1/2 := by
    have hid : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
      ⟨measurable_id.aemeasurable,Measure.map_id⟩
    exact fair_sign hid hv
  rw [show Z ⁻¹' Ioi (0 : ℝ)={ω | 0<Z ω} from rfl,hs] at he
  exact he

/-- The joint failure includes disagreement of the actual written bit and
failure of the entire exit certificate. The error can depend on the same
innovations as the comparison; its independence is never used. -/
theorem conditional_joint_failure (hZ : HasLaw Z (gaussianReal 0 v) μ) (hv : v ≠ 0)
    (hi : Indep (MeasurableSpace.comap Z inferInstance) past μ)
    (good : Set Ω) (E : Ω → ℝ) (bit : Ω → Bool) {b p : ℝ} (hb : 0 ≤ b)
    (error : ∀ ω ∈ good,|E ω| ≤ b)
    (native : ∀ ω ∈ good,bit ω=decide (0<Z ω+E ω))
    {A : Set Ω} (hA : MeasurableSet[past] A)
    (hbad : μ.real (A ∩ goodᶜ) ≤ p*μ.real A) :
    μ.real (A ∩ {ω | bit ω ≠ decide (0<Z ω) ∨ ω ∉ good}) ≤
      min 1 (p+2*b/Real.sqrt (2*Real.pi*v))*μ.real A := by
  have hslab : μ.real (A ∩ {ω | |Z ω| ≤ b}) ≤
      (2*b/Real.sqrt (2*Real.pi*v))*μ.real A := by
    have he : {ω | |Z ω| ≤ b}=Z ⁻¹' Icc (-b) b := by
      ext ω
      exact (abs_le : |Z ω| ≤ b ↔ -b ≤ Z ω ∧ Z ω ≤ b)
    rw [he,conditional_gaussian (mΩ := mΩ) (μ := μ) (past := past) (Z := Z)
      hZ hi hA measurableSet_Icc]
    exact mul_le_mul_of_nonneg_right (gaussian_slab hv hb) measureReal_nonneg
  have hsub : A ∩ {ω | bit ω ≠ decide (0<Z ω) ∨ ω ∉ good} ⊆
      (A ∩ goodᶜ) ∪ (A ∩ {ω | |Z ω| ≤ b}) := by
    rintro ω ⟨hω,hd | hg⟩
    · rcases disagreement_subset good Z E bit hb error native hd with hg | hs
      · exact Or.inl ⟨hω,hg⟩
      · exact Or.inr ⟨hω,hs⟩
    · exact Or.inl ⟨hω,hg⟩
  have hprice : μ.real (A ∩ {ω | bit ω ≠ decide (0<Z ω) ∨ ω ∉ good}) ≤
      (p+2*b/Real.sqrt (2*Real.pi*v))*μ.real A := by
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      ((add_le_add hbad hslab).trans_eq (add_mul _ _ _).symm))
  by_cases h : p+2*b/Real.sqrt (2*Real.pi*v) ≤ 1
  · simpa only [min_eq_right h] using hprice
  · rw [min_eq_left (le_of_not_ge h),one_mul]
    exact measureReal_mono inter_subset_left

end
end MindFormal.A695LogicPaper.PrivatePaper
