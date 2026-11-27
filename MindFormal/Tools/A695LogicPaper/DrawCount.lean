import MindFormal.Tools.A695LogicPaper.DrawSequential

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A pathwise finite program bound also bounds its expected number of
visits. The mode may depend on all earlier private bits. -/
theorem finite_visit_bill (mode : ℕ → Set Ω) (count cap : ℕ)
    (hm : ∀ k<count,MeasurableSet (mode k))
    (hc : ∀ ω,((Finset.range count).filter (fun k ↦ ω ∈ mode k)).card ≤ cap) :
    (∑ k ∈ Finset.range count,μ.real (mode k)) ≤ cap := by
  let f := fun k ↦ (mode k).indicator (fun _ : Ω ↦ (1 : ℝ))
  have hi (k : ℕ) (hk : k ∈ Finset.range count) : Integrable (f k) μ :=
    (integrable_const 1).indicator (hm k (Finset.mem_range.mp hk))
  have he (k : ℕ) (hk : k ∈ Finset.range count) :
      (∫ ω,f k ω ∂μ)=μ.real (mode k) :=
    integral_indicator_one (hm k (Finset.mem_range.mp hk))
  calc
    _ = ∫ ω,∑ k ∈ Finset.range count,f k ω ∂μ := by
      rw [integral_finsetSum _ hi]
      exact Finset.sum_congr rfl (fun k hk ↦ (he k hk).symm)
    _ ≤ ∫ _ : Ω,(cap : ℝ) ∂μ := by
      apply integral_mono (integrable_finsetSum _ hi) (integrable_const _)
      intro ω
      dsimp only
      have hh : (∑ k ∈ Finset.range count,f k ω)=
          (((Finset.range count).filter (fun k ↦ ω ∈ mode k)).card : ℝ) := by
        simp only [f,Set.indicator_apply]
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [hh]
      exact_mod_cast hc ω
    _ = _ := by simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]

omit [IsProbabilityMeasure μ] in
/-- First failures are disjoint from all later successful prefixes. This
union bound requires no independence and pays each actual first failure once. -/
theorem prefix_first_failures (initial : Set Ω) (stage : ℕ → Set Ω) (count : ℕ) :
    μ.real (initial ∩ prefixEvent stage count)ᶜ ≤ μ.real initialᶜ+
      ∑ k ∈ Finset.range count,μ.real ((initial ∩ prefixEvent stage k) ∩ (stage k)ᶜ) := by
  induction count with
  | zero => simp only [prefixEvent,inter_univ,Finset.range_zero,Finset.sum_empty,add_zero,le_refl]
  | succ k ih =>
    have he : (initial ∩ prefixEvent stage (k+1))ᶜ=
        (initial ∩ prefixEvent stage k)ᶜ ∪
          ((initial ∩ prefixEvent stage k) ∩ (stage k)ᶜ) := by
      ext ω
      simp only [prefixEvent,mem_compl_iff,mem_inter_iff,mem_union]
      tauto
    rw [he,Finset.sum_range_succ]
    exact (measureReal_union_le _ _).trans (by linarith)

/-- Adaptive Draw/ordinary counts give the printed separate primitive bill.
The caller must derive the stage prices on its actual known successful prefix. -/
theorem adaptive_prefix_bill (initial : Set Ω) (stage mode : ℕ → Set Ω)
    (count ordinary draws : ℕ) {po ps : ℝ} (ho : 0 ≤ po) (hs : 0 ≤ ps)
    (hm : ∀ k<count,MeasurableSet (mode k))
    (hordinary : ∀ ω,((Finset.range count).filter (fun k ↦ ω ∉ mode k)).card ≤ ordinary)
    (hdraws : ∀ ω,((Finset.range count).filter (fun k ↦ ω ∈ mode k)).card ≤ draws)
    (hstep : ∀ k<count,μ.real ((initial ∩ prefixEvent stage k) ∩ (stage k)ᶜ) ≤
      po*μ.real (mode k)ᶜ+ps*μ.real (mode k)) :
    μ.real (initial ∩ prefixEvent stage count)ᶜ ≤
      μ.real initialᶜ+(ordinary : ℝ)*po+(draws : ℝ)*ps := by
  have hd := finite_visit_bill (μ := μ) mode count draws hm hdraws
  have hc := finite_visit_bill (μ := μ) (fun k ↦ (mode k)ᶜ) count ordinary
    (fun k hk ↦ (hm k hk).compl) (by simpa only [mem_compl_iff] using hordinary)
  have hp := prefix_first_failures (μ := μ) initial stage count
  have hb := Finset.sum_le_sum (s := Finset.range count)
    (fun k hk ↦ hstep k (Finset.mem_range.mp hk))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hb
  have hpo := mul_le_mul_of_nonneg_left hc ho
  have hps := mul_le_mul_of_nonneg_left hd hs
  nlinarith

theorem finite_visit_bill_on (B : Set Ω) (hB : MeasurableSet B)
    (mode : ℕ → Set Ω) (count cap : ℕ)
    (hm : ∀ k<count,MeasurableSet (mode k))
    (hc : ∀ ω,((Finset.range count).filter (fun k ↦ ω ∈ mode k)).card ≤ cap) :
    (∑ k ∈ Finset.range count,μ.real (B ∩ mode k)) ≤ (cap : ℝ)*μ.real B := by
  let f := fun k ↦ (B ∩ mode k).indicator (fun _ : Ω ↦ (1 : ℝ))
  let g := B.indicator (fun _ : Ω ↦ (cap : ℝ))
  have hi (k : ℕ) (hk : k ∈ Finset.range count) : Integrable (f k) μ :=
    (integrable_const 1).indicator (hB.inter (hm k (Finset.mem_range.mp hk)))
  have he (k : ℕ) (hk : k ∈ Finset.range count) :
      (∫ ω,f k ω ∂μ)=μ.real (B ∩ mode k) :=
    integral_indicator_one (hB.inter (hm k (Finset.mem_range.mp hk)))
  calc
    _ = ∫ ω,∑ k ∈ Finset.range count,f k ω ∂μ := by
      rw [integral_finsetSum _ hi]
      exact Finset.sum_congr rfl (fun k hk ↦ (he k hk).symm)
    _ ≤ ∫ ω,g ω ∂μ := by
      apply integral_mono (integrable_finsetSum _ hi) ((integrable_const _).indicator hB)
      intro ω
      dsimp only
      by_cases hb : ω ∈ B
      · have hh : (∑ k ∈ Finset.range count,f k ω)=
            (((Finset.range count).filter (fun k ↦ ω ∈ mode k)).card : ℝ) := by
          simp only [f,Set.indicator_apply,mem_inter_iff,hb,true_and]
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [hh]
        simpa only [g,Set.indicator_of_mem hb] using
          (show (((Finset.range count).filter (fun k ↦ ω ∈ mode k)).card : ℝ) ≤ cap by
            exact_mod_cast hc ω)
      · simp only [f,Set.indicator_apply,mem_inter_iff,hb,false_and,ite_false,
          Finset.sum_const_zero,le_refl]
    _ = _ := by rw [integral_indicator_const _ hB]; simp only [smul_eq_mul,mul_comm]

omit [IsProbabilityMeasure μ] in
theorem prefix_first_failures_on (B : Set Ω) (stage : ℕ → Set Ω) (count : ℕ) :
    μ.real (B ∩ (prefixEvent stage count)ᶜ) ≤
      ∑ k ∈ Finset.range count,μ.real ((B ∩ prefixEvent stage k) ∩ (stage k)ᶜ) := by
  induction count with
  | zero => simp only [prefixEvent,compl_univ,inter_empty,measureReal_empty,
      Finset.range_zero,Finset.sum_empty,le_refl]
  | succ k ih =>
    have he : B ∩ (prefixEvent stage (k+1))ᶜ=
        (B ∩ (prefixEvent stage k)ᶜ) ∪
          ((B ∩ prefixEvent stage k) ∩ (stage k)ᶜ) := by
      ext ω
      simp only [prefixEvent,mem_compl_iff,mem_inter_iff,mem_union]
      tauto
    rw [he,Finset.sum_range_succ]
    exact (measureReal_union_le _ _).trans (by linarith)

theorem adaptive_prefix_bill_on (B : Set Ω) (hB : MeasurableSet B)
    (stage mode : ℕ → Set Ω) (count ordinary draws : ℕ) {po ps : ℝ}
    (ho : 0 ≤ po) (hs : 0 ≤ ps)
    (hm : ∀ k<count,MeasurableSet (mode k))
    (hordinary : ∀ ω,((Finset.range count).filter (fun k ↦ ω ∉ mode k)).card ≤ ordinary)
    (hdraws : ∀ ω,((Finset.range count).filter (fun k ↦ ω ∈ mode k)).card ≤ draws)
    (hstep : ∀ k<count,μ.real ((B ∩ prefixEvent stage k) ∩ (stage k)ᶜ) ≤
      po*μ.real (B ∩ (mode k)ᶜ)+ps*μ.real (B ∩ mode k)) :
    μ.real (B ∩ (prefixEvent stage count)ᶜ) ≤
      ((ordinary : ℝ)*po+(draws : ℝ)*ps)*μ.real B := by
  have hd := finite_visit_bill_on (μ := μ) B hB mode count draws hm hdraws
  have hc := finite_visit_bill_on (μ := μ) B hB (fun k ↦ (mode k)ᶜ) count ordinary
    (fun k hk ↦ (hm k hk).compl) (by simpa only [mem_compl_iff] using hordinary)
  have hp := prefix_first_failures_on (μ := μ) B stage count
  have hb := Finset.sum_le_sum (s := Finset.range count)
    (fun k hk ↦ hstep k (Finset.mem_range.mp hk))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hb
  have hpo := mul_le_mul_of_nonneg_left hc ho
  have hps := mul_le_mul_of_nonneg_left hd hs
  nlinarith

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem prefixEvent_subset {stage : ℕ → Set Ω} {m n : ℕ} (h : m ≤ n) :
    prefixEvent stage n ⊆ prefixEvent stage m := by
  induction n with
  | zero =>
    have he : m=0 := by omega
    subst m
    exact Subset.rfl
  | succ n ih =>
    by_cases he : m=n+1
    · rw [he]
    · exact (inter_subset_left.trans (ih (by omega)))

theorem measureReal_mono_almostSure {S T : Set Ω}
    (h : ∀ᵐ ω ∂μ,ω ∈ S → ω ∈ T) : μ.real S ≤ μ.real T := by
  have he : S=ᵐ[μ] S ∩ T := by
    filter_upwards [h] with ω hω
    apply propext
    change (ω ∈ S) ↔ (ω ∈ S ∧ ω ∈ T)
    tauto
  rw [measureReal_congr he]
  exact measureReal_mono inter_subset_right

end
end MindFormal.A695LogicPaper.PrivatePaper
