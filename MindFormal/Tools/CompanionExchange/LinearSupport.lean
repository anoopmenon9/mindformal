import Mathlib

set_option linter.style.header false

namespace MindFormal.CompanionExchange
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
attribute [local instance] Classical.decEq

variable {Ω I J : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

theorem covariance_ae_congr {f g f' g' : Ω → ℝ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') : cov[f, g; μ] = cov[f', g'; μ] := by
  unfold covariance
  rw [integral_congr_ae hf, integral_congr_ae hg]
  apply integral_congr_ae
  filter_upwards [hf, hg] with ω hf hg
  rw [hf, hg]

def matrixLoading [Fintype J] (Γ : I → J → ℝ) : (J → ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j, Γ i j • ContinuousLinearMap.proj j

theorem matrixLoading_apply [Fintype J] (Γ : I → J → ℝ) (z : J → ℝ) (i : I) :
    matrixLoading Γ z i = ∑ j, Γ i j * z j := by
  simp [matrixLoading]

/-- A finite constant loading has precisely its linear range as support
when its source vector gives positive mass to every nonempty open set.
This includes rank-deficient loadings without inventing ambient density. -/
theorem linear_image_support [Finite I] [Finite J] (F : Ω → J → ℝ) (hm : Measurable F)
    (hp : ∀ U : Set (J → ℝ), IsOpen U → U.Nonempty → 0 < μ (F ⁻¹' U))
    (L : (J → ℝ) →L[ℝ] (I → ℝ)) :
    (μ.map (fun ω ↦ L (F ω))).support = Set.range L := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  have hmap : Measurable (fun ω ↦ L (F ω)) := L.continuous.measurable.comp hm
  have hc : IsClosed (Set.range L) := by
    change IsClosed (LinearMap.range L.toLinearMap : Set (I → ℝ))
    exact (LinearMap.range L.toLinearMap).closed_of_finiteDimensional
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed hc
    rw [mem_ae_iff, Measure.map_apply hmap hc.isOpen_compl.measurableSet]
    have he : (fun ω ↦ L (F ω)) ⁻¹' (Set.range L)ᶜ = ∅ := by
      ext ω
      simp
    rw [he, measure_empty]
  · rw [Measure.support_eq_forall_isOpen]
    rintro _ ⟨z, rfl⟩ U hz hU
    rw [Measure.map_apply hmap hU.measurableSet]
    exact hp (L ⁻¹' U) (hU.preimage L.continuous) ⟨z, hz⟩

theorem loaded_covariance [Fintype J] [IsFiniteMeasure μ]
    (F : Ω → J → ℝ) (hF : ∀ j, MemLp (fun ω ↦ F ω j) 2 μ)
    (q : ℝ) (hc : ∀ i j, cov[fun ω ↦ F ω i, fun ω ↦ F ω j; μ] =
      if i = j then q else 0) (Γ : I → J → ℝ) (i k : I) :
    cov[fun ω ↦ matrixLoading Γ (F ω) i, fun ω ↦ matrixLoading Γ (F ω) k; μ] =
      q * ∑ j, Γ i j * Γ k j := by
  simp_rw [matrixLoading_apply]
  rw [covariance_fun_sum_fun_sum (fun j ↦ (hF j).const_mul (Γ i j))
    (fun j ↦ (hF j).const_mul (Γ k j))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hc]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end MindFormal.CompanionExchange
