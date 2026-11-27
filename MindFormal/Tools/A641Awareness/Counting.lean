import Mathlib

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable {C Ω : Type*} [Fintype C] [MeasurableSpace Ω]

def awareCount (bar : ℝ) (x : C → ℝ) : ℝ :=
  (Finset.univ.filter (fun i ↦ bar ≤ x i)).card

theorem awareCount_sum (bar : ℝ) (x : C → ℝ) :
    awareCount bar x=∑ i,if bar ≤ x i then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,awareCount]

theorem awareCount_bounds (bar : ℝ) (x : C → ℝ) (hx : ∀ i,0 ≤ x i) :
    0 ≤ awareCount bar x ∧ awareCount bar x ≤ Fintype.card C ∧
      awareCount bar x*bar ≤ ∑ i,x i := by
  let S := Finset.univ.filter (fun i ↦ bar ≤ x i)
  refine ⟨Nat.cast_nonneg _,?_,?_⟩
  · change (S.card : ℝ) ≤ (Fintype.card C : ℝ)
    exact_mod_cast Finset.card_le_univ S
  · calc
      _ = ∑ _i ∈ S,bar := by simp [awareCount,S]
      _ ≤ ∑ i ∈ S,x i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i,x i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ ↦ hx i)

theorem awareCount_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → C → ℝ) (bar : ℝ) (hX : ∀ i,Measurable (fun ω ↦ X ω i)) :
    Integrable (fun ω ↦ awareCount bar (X ω)) μ := by
  simp_rw [awareCount_sum]
  apply integrable_finsetSum
  intro i _
  have hi : Integrable ({ω | bar ≤ X ω i}.indicator (fun _ : Ω ↦ (1:ℝ))) μ :=
    (integrable_const (1:ℝ)).indicator (measurableSet_le measurable_const (hX i))
  convert hi using 1
  ext ω
  by_cases h : bar ≤ X ω i <;> simp [h]

theorem awareCount_measurable (X : Ω → C → ℝ) (bar : ℝ)
    (hX : ∀ i,Measurable (fun ω ↦ X ω i)) :
    Measurable (fun ω ↦ awareCount bar (X ω)) := by
  simp_rw [awareCount_sum]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_le measurable_const (hX i))
    measurable_const measurable_const

theorem expected_count (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → C → ℝ) (hX : ∀ i,Measurable (fun ω ↦ X ω i))
    (hx : ∀ᵐ ω ∂μ,∀ i,0 ≤ X ω i) (hi : ∀ i,Integrable (fun ω ↦ X ω i) μ)
    {bar U : ℝ} (hb : 0 < bar) (hU : (∫ ω,∑ i,X ω i ∂μ) ≤ U) :
    (∫ ω,awareCount bar (X ω) ∂μ) ≤ min (Fintype.card C : ℝ) (U/bar) := by
  have hc := awareCount_integrable μ X bar hX
  have hs := integrable_finsetSum Finset.univ (fun i _ ↦ hi i)
  apply le_min
  · have hm := integral_mono_ae hc (integrable_const (Fintype.card C : ℝ))
      (by filter_upwards [hx] with ω hω; exact (awareCount_bounds bar (X ω) hω).2.1)
    simpa only [integral_const,probReal_univ,one_smul] using hm
  · apply (le_div_iff₀ hb).mpr
    rw [← integral_mul_const]
    exact (integral_mono_ae (hc.mul_const bar) hs
      (by filter_upwards [hx] with ω hω; exact (awareCount_bounds bar (X ω) hω).2.2)).trans hU

theorem count_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → C → ℝ) (hX : ∀ i,Measurable (fun ω ↦ X ω i))
    (hx : ∀ᵐ ω ∂μ,∀ i,0 ≤ X ω i) (hi : ∀ i,Integrable (fun ω ↦ X ω i) μ)
    {bar U m : ℝ} (hb : 0 < bar) (hm : 0 < m)
    (hU : (∫ ω,∑ i,X ω i ∂μ) ≤ U) :
    μ.real {ω | m ≤ awareCount bar (X ω)} ≤ min 1 (U/(m*bar)) := by
  let S := {ω | m ≤ awareCount bar (X ω)}
  have hc := awareCount_integrable μ X bar hX
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (awareCount_measurable X bar hX)
  have hSi : Integrable (S.indicator (fun _ : Ω ↦ (1:ℝ))) μ :=
    (integrable_const (1:ℝ)).indicator hS
  have hs := integrable_finsetSum Finset.univ (fun i _ ↦ hi i)
  have hbnd : ∀ᵐ ω ∂μ,(m*bar)*S.indicator (fun _ : Ω ↦ (1:ℝ)) ω ≤ ∑ i,X ω i := by
    filter_upwards [hx] with ω hωx
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω]
      have hh : m ≤ awareCount bar (X ω) := hω
      simpa only [mul_one] using (mul_le_mul_of_nonneg_right hh hb.le).trans
        (awareCount_bounds bar (X ω) hωx).2.2
    · rw [indicator_of_notMem hω,mul_zero]
      exact Finset.sum_nonneg (fun i _ ↦ hωx i)
  have hmean := (integral_mono_ae (hSi.const_mul (m*bar)) hs hbnd).trans hU
  rw [integral_const_mul,integral_indicator_const _ hS] at hmean
  apply le_min measureReal_le_one
  apply (le_div_iff₀ (mul_pos hm hb)).mpr
  simpa only [S,smul_eq_mul,mul_one,one_mul,mul_comm] using hmean

end
end MindFormal.A641Awareness
