import MindFormal.Tools.A640Standards.Sampling
import MindFormal.Tools.SequentialEvents
import Mathlib.Probability.HasLaw

set_option linter.style.header false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

def empirical {Ω R I : Type*} [Fintype I] (Z : I → Ω → R) (f : R → ℝ) (ω : Ω) : ℝ :=
  (∑ i, f (Z i ω))/(Fintype.card I : ℝ)

/-- The sample unit is a complete record. Only these units are assumed
independent; arbitrary dependence is retained within each record. -/
theorem normalized_record_tail {Ω R I : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [Fintype I] [Nonempty I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Measure R) (Z : I → Ω → R) (hm : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ) (law : ∀ i, HasLaw (Z i) ρ μ)
    (f : R → ℝ) (hf : Measurable f) (hb : ∀ r, f r ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |empirical Z f ω-∫ r, f r ∂ρ|} ≤
      2 * Real.exp (-2 * (Fintype.card I : ℝ) * ε^2) := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hi := hind.comp (fun _ ↦ f) (fun _ ↦ hf)
  have he (i) : (∫ ω, f (Z i ω) ∂μ)=∫ r, f r ∂ρ :=
    (law i).integral_comp hf.aestronglyMeasurable
  have hs (ω) : (∑ i, (f (Z i ω) - (∫ z, f (Z i z) ∂μ))) =
      (Fintype.card I : ℝ) * (empirical Z f ω-∫ r, f r ∂ρ) := by
    simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, empirical]
    field_simp
  have hset : {ω | ε ≤ |empirical Z f ω-∫ r, f r ∂ρ|} =
      {ω | (Fintype.card I : ℝ) * ε ≤ |∑ i, (f (Z i ω) - (∫ z, f (Z i z) ∂μ))|} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [hs, abs_mul, abs_of_pos hn]
    exact (mul_le_mul_iff_right₀ hn).symm
  rw [hset]
  have hh := A640Standards.bounded_sampling μ (fun i ω ↦ f (Z i ω))
    (fun i ↦ hf.comp (hm i)) hi
    (fun i ↦ Filter.Eventually.of_forall (fun ω ↦ hb (Z i ω))) (mul_nonneg hn.le hε)
  have hexp : -((Fintype.card I : ℝ) * ε)^2/(2 * (Fintype.card I : ℝ) * (1/4)) =
      -2 * (Fintype.card I : ℝ) * ε^2 := by field_simp; ring
  simpa only [hexp] using hh

/-- A finite test/alphabet/load/sweep family pays its complete union bill. -/
theorem sampled_record_event {Ω R I Q : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [Fintype I] [Nonempty I] [Fintype Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Measure R) (Z : I → Ω → R)
    (hm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) (law : ∀ i, HasLaw (Z i) ρ μ)
    (f : Q → R → ℝ) (hf : ∀ q, Measurable (f q))
    (hb : ∀ q r, f q r ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 ((Fintype.card Q : ℝ) * 2 *
        Real.exp (-2 * (Fintype.card I : ℝ) * ε^2)) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ q, |empirical Z (f q) ω-∫ r, f q r ∂ρ| < ε := by
  have ht := fun q ↦ normalized_record_tail μ ρ Z hm hind law (f q) (hf q) (hb q) hε
  obtain ⟨good, hgood, _, hg, hp⟩ := finite_certificate_event μ univ MeasurableSet.univ
    (ε := 0) (by simp) (fun q ↦ {ω | ε ≤ |empirical Z (f q) ω-∫ r, f q r ∂ρ|})
    (fun _ ↦ 2 * Real.exp (-2 * (Fintype.card I : ℝ) * ε^2)) ht
    (Q := fun _ ↦ True) (Filter.Eventually.of_forall (fun _ ↦ trivial))
  refine ⟨good, hgood, ?_, fun ω hω q ↦ lt_of_not_ge ((hg ω hω).2 q)⟩
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, zero_add] using hp

/-- Joint completion conditioning uses the empirically observed complete
mass. The denominator price is derived, and requires epsilon < mass. -/
theorem conditional_ratio {a m ahat mhat ε : ℝ}
    (hm : 0 < m) (hε : 0 ≤ ε) (hsmall : ε < m) (ha : a ∈ Icc 0 m)
    (he : |ahat - a| ≤ ε) (hd : |mhat - m| ≤ ε) :
    0 < mhat ∧ |ahat/mhat - a/m| ≤ 2 * ε/(m - ε) := by
  have hden : m - ε ≤ mhat := by linarith [(abs_le.mp hd).1]
  have hp : 0 < mhat := (sub_pos.mpr hsmall).trans_le hden
  have hr : |a/m| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha.1 hm.le)]
    exact (div_le_one hm).mpr ha.2
  rw [abs_div, abs_of_pos hm] at hr
  have hid : ahat/mhat - a/m = (ahat - a)/mhat + (a/m) * ((m - mhat)/mhat) := by
    field_simp; ring
  have ht : |ahat/mhat - a/m| ≤ (ε + ε)/mhat := by
    rw [hid]
    apply (abs_add_le _ _).trans
    simp only [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hm, abs_sub_comm m mhat]
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_right he hp.le)
      ((mul_le_mul hr (div_le_div_of_nonneg_right hd hp.le)
        (div_nonneg (abs_nonneg _) hp.le) (by norm_num)).trans_eq (one_mul _))
  refine ⟨hp, ?_⟩
  have hh := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε)
    (sub_pos.mpr hsmall) hden
  calc
    |ahat/mhat - a/m| ≤ (ε + ε)/mhat := ht
    _ = 2 * ε/mhat := by ring
    _ ≤ 2 * ε/(m - ε) := hh

end
end MindFormal.A654StandardsWhole
