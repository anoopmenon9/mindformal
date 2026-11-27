import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory
open scoped ENNReal
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]

def conditionalProbability (m : MeasurableSpace Ω) (S : Set Ω) : Ω → ℝ :=
  μ[S.indicator (fun _ ↦ (1 : ℝ)) | m]

omit [IsProbabilityMeasure μ] in
theorem conditionalProbability_bounds (m : MeasurableSpace Ω) (S : Set Ω) :
    ∀ᵐ ω ∂μ, conditionalProbability μ m S ω ∈ Icc (0 : ℝ) 1 := by
  have h0 : ∀ ω, 0 ≤ S.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω; by_cases h : ω ∈ S <;> simp [h]
  have h1 : ∀ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
    intro ω; by_cases h : ω ∈ S <;> simp [h]
  filter_upwards [condExp_nonneg (.of_forall h0),
    condExp_le_nonneg_const (m := m) zero_le_one (.of_forall h1)] with ω hω hω'
  exact ⟨hω,hω'⟩

/-- Uniform confidence on every known subevent gives a pointwise
conditional probability bound on the successful preparation event.
Thus independent potential continuations may be paired conditional on
the full history before averaging; marginal products are unnecessary. -/
theorem conditionalProbability_lower (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    {A B : Set Ω} (hA : MeasurableSet[m] A) (hB : MeasurableSet[m₀] B) (a : ℝ)
    (h : ∀ F : Set Ω, MeasurableSet[m] F → F ⊆ A →
      a * μ.real F ≤ μ.real (F ∩ B)) :
    ∀ᵐ ω ∂μ, ω ∈ A → a ≤ conditionalProbability μ m B ω := by
  let q := conditionalProbability μ m B
  have hqm : StronglyMeasurable[m] q := stronglyMeasurable_condExp
  have hqi : Integrable q μ := integrable_condExp
  have hbint : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const _).indicator hB
  have haint : Integrable (A.indicator (fun _ ↦ a)) (μ.trim hm) :=
    (integrable_const _).indicator hA
  have hqint : Integrable (A.indicator q) (μ.trim hm) :=
    (Integrable.trim hm hqi hqm).indicator hA
  have hle : A.indicator (fun _ ↦ a) ≤ᵐ[μ.trim hm] A.indicator q := by
    apply ae_le_of_forall_setIntegral_le haint hqint
    intro F hF _
    rw [← setIntegral_trim hm (stronglyMeasurable_const.indicator hA) hF,
      ← setIntegral_trim hm (hqm.indicator hA) hF]
    rw [setIntegral_indicator (hm A hA),setIntegral_indicator (hm A hA)]
    change (∫ _ in F ∩ A, a ∂μ) ≤ ∫ ω in F ∩ A,
      μ[B.indicator (fun _ ↦ (1 : ℝ)) | m] ω ∂μ
    rw [setIntegral_condExp hm hbint (hF.inter hA),setIntegral_indicator hB,
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one]
    simpa only [mul_comm] using h (F ∩ A) (hF.inter hA) inter_subset_right
  filter_upwards [ae_le_of_ae_le_trim hle] with ω hω hωA
  simpa only [indicator_of_mem hωA] using hω

theorem conditionalProbability_lower_of_ratio (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    {A B : Set Ω} (hA : MeasurableSet[m] A) (hB : MeasurableSet[m₀] B) (a : ℝ)
    (h : ∀ F : Set Ω, MeasurableSet[m] F → F ≤ᵐ[μ] A → 0 < μ.real F →
      a ≤ μ.real (F ∩ B)/μ.real F) :
    ∀ᵐ ω ∂μ, ω ∈ A → a ≤ conditionalProbability μ m B ω := by
  apply conditionalProbability_lower μ m hm hA hB a
  intro F hF hFA
  by_cases hpos : 0 < μ.real F
  · exact (le_div_iff₀ hpos).mp (h F hF (.of_forall hFA) hpos)
  · have hz : μ.real F = 0 := le_antisymm (le_of_not_gt hpos) measureReal_nonneg
    rw [hz,mul_zero]
    exact measureReal_nonneg

end
end MindFormal.A699Shared
