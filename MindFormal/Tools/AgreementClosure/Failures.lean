import MindFormal.Tools.GroupsWorld.CertifiedWaiting
set_option linter.style.header false

/-! Branch-uniform conditional bills. The reached event includes all
preceding certification and is known before this test; unreached tests cost zero. -/

namespace MindFormal.AgreementClosure
noncomputable section
open MeasureTheory Set
open scoped BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem conditional_failure_bill {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {reached fault : Set Ω} (hr : MeasurableSet[m] reached) (hf : MeasurableSet[mΩ] fault)
    {epsilon : ℝ} (he : 0 ≤ epsilon)
    (hb : ∀ᵐ ω ∂μ, ω ∈ reached →
      μ[fault.indicator (1 : Ω → ℝ) | m] ω ≤ epsilon) :
    μ.real (reached ∩ fault) ≤ epsilon := by
  have hi : Integrable (fault.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hf
  have hce : ∫ ω in reached, μ[fault.indicator (1 : Ω → ℝ) | m] ω ∂μ =
      μ.real (reached ∩ fault) := by
    rw [setIntegral_condExp hm hi hr, setIntegral_indicator hf]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  have h : (∫ ω in reached, μ[fault.indicator (1 : Ω → ℝ) | m] ω ∂μ) ≤
      ∫ _ in reached, epsilon ∂μ := by
    apply integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
    exact (ae_restrict_iff' (hm _ hr)).mpr hb
  rw [hce, setIntegral_const, smul_eq_mul] at h
  exact h.trans (mul_le_of_le_one_left he measureReal_le_one)

/-- Each entry space contains the complete incoming certified branch.
`fault` tests its actual subsequent native experiment; `reached` excludes
positions skipped by the branch or following an earlier failure. -/
structure FiniteTests (μ : Measure Ω) [IsProbabilityMeasure μ] (q : ℕ) where
  entrySpace : Fin q → MeasurableSpace Ω
  entry_le : ∀ j, entrySpace j ≤ mΩ
  reached : Fin q → Set Ω
  reached_known : ∀ j, MeasurableSet[entrySpace j] (reached j)
  fault : Fin q → Set Ω
  fault_measurable : ∀ j, MeasurableSet (fault j)
  epsilon : Fin q → ℝ
  nonnegative : ∀ j, 0 ≤ epsilon j
  conditional : ∀ j, ∀ᵐ ω ∂μ, ω ∈ reached j →
    μ[(fault j).indicator (1 : Ω → ℝ) | entrySpace j] ω ≤ epsilon j

namespace FiniteTests
variable {q : ℕ} (T : FiniteTests μ q)

def failed : Set Ω := ⋃ j, T.reached j ∩ T.fault j
def bill : ℝ := ∑ j, T.epsilon j

theorem failed_measurable : MeasurableSet T.failed :=
  MeasurableSet.iUnion fun j ↦
    (T.entry_le j _ (T.reached_known j)).inter (T.fault_measurable j)

theorem failed_bound : μ.real T.failed ≤ T.bill := by
  apply (measureReal_iUnion_fintype_le _).trans
  exact Finset.sum_le_sum fun j _ ↦ conditional_failure_bill
    (T.entry_le j) (T.reached_known j) (T.fault_measurable j)
    (T.nonnegative j) (T.conditional j)

theorem unreached (j : Fin q) (h : T.reached j = ∅) :
    μ.real (T.reached j ∩ T.fault j) = 0 := by rw [h]; simp

end FiniteTests
end
end MindFormal.AgreementClosure
