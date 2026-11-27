import Mathlib.Probability.Moments.SubGaussian
set_option linter.style.header false

/-! TR3's optional independent-teacher bill and its printed sufficient
count algebra. These are separate from the native selection certificate;
the deterministic teacher has zero teacher error. -/
namespace MindFormal.PageReductions.Role
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The Bernoulli indicator case is included in these bounded indicators.
Independence and the primitive one-trial mean are the teacher's specified law. -/
theorem teacher_bill {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Icc (0 : ℝ) 1)
    (hi : iIndepFun X μ) {π r : ℝ} (hmean : ∀ i, ∫ ω, X i ω ∂μ = π) (hr : r < π) :
    μ.real {ω | (∑ i, X i ω) < n*r} ≤ Real.exp (-2*n*(π-r)^2) := by
  have hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ π-X i ω) (1/4 : ℝ≥0) μ := by
    intro i
    have hh := (hasSubgaussianMGF_of_mem_Icc (hX i) (hb i)).neg
    norm_num [hmean i,Pi.neg_def] at hh
    exact hh
  have hind := hi.comp (fun _ x ↦ π-x) (fun _ ↦ measurable_const.sub measurable_id)
  have hh := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (c := fun _ ↦ (1/4 : ℝ≥0)) (s := Finset.univ) (fun i _ ↦ hsub i)
    (ε := n*(π-r)) (mul_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hr).le)
  have hinc : {ω | (∑ i, X i ω) < n*r} ⊆ {ω | n*(π-r) ≤ ∑ i, (π-X i ω)} := by
    intro ω hω
    simp only [mem_ofPred_eq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    change (∑ i, X i ω) < n*r at hω
    linarith
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : -(n*(π-r))^2/(2*∑ _i : Fin n, ((1/4 : ℝ≥0):ℝ)) = -2*n*(π-r)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    field_simp
    ring
  exact (measureReal_mono hinc).trans (hh.trans_eq (by simp only [NNReal.coe_sum]; rw [he]))

/-- The printed count leaves a strict native-role interval; its eventual
winner still comes from the separately proved race, not this algebra. -/
theorem count_gap {σ g η ηpath late path r u0 u1 n : ℝ} (hσ : 0 < σ)
    (hd : 0 < r * u0 - (1 - r) * u1)
    (hn : 4 * σ * (g + η + ηpath + late + path) / (r * u0 - (1 - r) * u1) < n) :
    n*(1-r)*u1/(4*σ)+ηpath+path < n*r*u0/(4*σ)-g-η-late := by
  have h := (div_lt_iff₀ hd).mp hn
  apply (lt_sub_iff_add_lt).mpr
  apply (lt_sub_iff_add_lt).mpr
  apply (lt_sub_iff_add_lt).mpr
  apply (lt_div_iff₀ (by positivity : 0 < 4*σ)).mpr
  field_simp at *
  nlinarith

end
end MindFormal.PageReductions.Role
