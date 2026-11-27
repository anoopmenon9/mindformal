import Mathlib.Probability.Moments.SubGaussian

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- Finite independently replicated records give a two-sided sampling
bill. The hypothesis is independence of original replicate records, not
independence of responses inside a coupled encounter. -/
theorem bounded_sampling {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : I → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i : I,(X i ω-(∫ z,X i z ∂μ))|} ≤
      2*Real.exp (-ε^2/(2*(Fintype.card I : ℝ)*(1/4))) := by
  let Y : I → Ω → ℝ := fun i ω ↦ X i ω-∫ z,X i z ∂μ
  have hi : iIndepFun Y μ := hind.comp
    (fun i x ↦ x-∫ z,X i z ∂μ) (fun _ ↦ measurable_id.sub_const _)
  have hs : ∀ i,HasSubgaussianMGF (Y i) (1/4) μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hb i)
    norm_num at h
    exact h
  have hp := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (s := Finset.univ) (fun i _ ↦ hs i) hε
  have hn := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (hi.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
    (s := Finset.univ) (fun i _ ↦ (hs i).neg) hε
  have hd : (2 : ℝ)*(↑(∑ _i : I,(1/4 : ℝ≥0)) : ℝ)=
      2*(Fintype.card I : ℝ)*(1/4) := by
    simp [mul_assoc]
  rw [hd] at hp hn
  simp only [Function.comp_apply] at hn
  have he : {ω | ε ≤ |∑ i,Y i ω|} =
      {ω | ε ≤ ∑ i,Y i ω} ∪ {ω | ε ≤ ∑ i,-Y i ω} := by
    ext ω
    simp only [mem_union,mem_ofPred_eq,Finset.sum_neg_distrib,le_abs]
  change μ.real {ω | ε ≤ |∑ i,Y i ω|} ≤ _
  rw [he]
  have hu := measureReal_union_le (μ := μ)
    {ω | ε ≤ ∑ i,Y i ω} {ω | ε ≤ ∑ i,-Y i ω}
  have ht := hu.trans (add_le_add hp hn)
  linarith

end
end MindFormal.A640Standards
