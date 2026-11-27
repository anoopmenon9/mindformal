import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Stable finite dimensional linear evolution, including nonsymmetric
operators with arbitrary generalized eigenspaces. -/

namespace MindFormal.A695LearningValue
noncomputable section
open Set Filter NormedSpace
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

local instance : NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)

theorem exp_apply_truncated (D : E →L[ℂ] E) (x : E) (m : ℕ)
    (hm : (D ^ m) x = 0) (z : ℂ) :
    exp (z • D) x = ∑ k ∈ Finset.range m, (z ^ k / (k.factorial : ℂ)) • (D ^ k) x := by
  have htail (k : ℕ) (hk : m ≤ k) : (D ^ k) x = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm m l, pow_add, mul_apply_eq_comp, hm, map_zero]
  have hs : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (z • D) ^ k)
      (exp (z • D)) := by
    simpa only [NormedSpace.exp_eq_tsum ℂ] using
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • D)).hasSum
  have he := hs.map (ContinuousLinearMap.apply ℂ E x) (ContinuousLinearMap.apply ℂ E x).continuous
  have ht : HasSum (fun k : ℕ ↦ (z ^ k / (k.factorial : ℂ)) • (D ^ k) x)
      (exp (z • D) x) := by
    change HasSum (fun k : ℕ ↦ (((k.factorial : ℂ)⁻¹) • (z • D) ^ k) x)
      (exp (z • D) x) at he
    convert he using 1
    funext k
    simp only [smul_pow, smul_apply, smul_smul, div_eq_mul_inv, mul_comm]
  rw [← ht.tsum_eq]
  apply tsum_eq_sum
  intro k hk
  rw [htail k (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hk)), smul_zero]

theorem exp_generalized_eigenvector (T : E →L[ℂ] E) (ζ : ℂ) (x : E) (m : ℕ)
    (hm : ((T - ζ • 1) ^ m) x = 0) (t : ℝ) :
    exp ((-t : ℂ) • T) x = Complex.exp ((-t : ℂ) * ζ) •
      ∑ k ∈ Finset.range m, (((-t : ℂ) ^ k) / (k.factorial : ℂ)) •
        ((T - ζ • 1) ^ k) x := by
  let D := T - ζ • 1
  have hsplit : (-t : ℂ) • T = ((-t : ℂ) * ζ) • (1 : E →L[ℂ] E) + (-t : ℂ) • D := by
    dsimp [D]
    module
  have hc : Commute (((-t : ℂ) * ζ) • (1 : E →L[ℂ] E)) ((-t : ℂ) • D) :=
    (Commute.one_left _).smul_left _
  have hexp : exp (((-t : ℂ) * ζ) • (1 : E →L[ℂ] E)) =
      Complex.exp ((-t : ℂ) * ζ) • (1 : E →L[ℂ] E) := by
    simpa only [Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ] using
      (NormedSpace.map_exp (algebraMap ℂ (E →L[ℂ] E))
        (continuous_algebraMap _ _) ((-t : ℂ) * ζ)).symm
  rw [hsplit, NormedSpace.exp_add_of_commute hc, mul_apply_eq_comp,
    hexp, smul_apply, one_apply_eq_self,
    exp_apply_truncated D x m hm]

theorem stable_eigenvector_decay (T : E →L[ℂ] E) (ζ : ℂ) (hζ : 0 < ζ.re)
    (x : E) (m : ℕ) (hm : ((T - ζ • 1) ^ m) x = 0) :
    Tendsto (fun t : ℝ ↦ exp ((-t : ℂ) • T) x) atTop (𝓝 0) := by
  have hterm (k : ℕ) : Tendsto (fun t : ℝ ↦
      (Complex.exp ((-t : ℂ) * ζ) * (((-t : ℂ) ^ k) / (k.factorial : ℂ))) •
        ((T - ζ • 1) ^ k) x) atTop (𝓝 0) := by
    have hscalar : Tendsto (fun t : ℝ ↦ Complex.exp ((-t : ℂ) * ζ) *
        (((-t : ℂ) ^ k) / (k.factorial : ℂ))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) ζ.re hζ).div_const
        (k.factorial : ℝ)
      simp only [zero_div] at hr
      apply hr.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul,
        sub_zero, norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht, Complex.norm_natCast, Real.rpow_natCast]
      ring_nf
    simpa only [zero_smul] using hscalar.smul_const (((T - ζ • 1) ^ k) x)
  have hs := tendsto_finsetSum (Finset.range m) (fun k _ ↦ hterm k)
  simpa only [Finset.sum_const_zero] using hs.congr (fun t ↦ by
    rw [exp_generalized_eigenvector T ζ x m hm t, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul])

/-- Strictly positive real parts of all eigenvalues suffice for decay.
No diagonalizability, symmetry, coercive Euclidean norm or simple spectrum
is assumed. Polynomial terms from generalized eigenvectors are retained. -/
theorem stable_complex_decay [FiniteDimensional ℂ E] (T : E →L[ℂ] E)
    (hstable : ∀ ζ, Module.End.HasEigenvalue T.toLinearMap ζ → 0 < ζ.re) (x : E) :
    Tendsto (fun t : ℝ ↦ exp ((-t : ℂ) • T) x) atTop (𝓝 0) := by
  let f : Module.End ℂ E := T.toLinearMap
  have hx : x ∈ ⨆ ζ, f.maxGenEigenspace ζ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction (fun ζ ↦ f.maxGenEigenspace ζ)
    (motive := fun v ↦ Tendsto (fun t : ℝ ↦ exp ((-t : ℂ) • T) v) atTop (𝓝 0))
    hx ?_ ?_ ?_
  · intro ζ v hv
    by_cases hz : v = 0
    · simp only [hz, map_zero]
      exact tendsto_const_nhds
    have he : f.HasEigenvalue ζ := by
      apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := Module.finrank ℂ E)
      intro hb
      have hv' : v ∈ f.genEigenspace ζ (Module.finrank ℂ E) := by
        simpa only [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] using hv
      rw [hb] at hv'
      exact hz hv'
    apply stable_eigenvector_decay T ζ (hstable ζ he) v (Module.finrank ℂ E)
    have hv' : v ∈ f.genEigenspace ζ (Module.finrank ℂ E) := by
      simpa only [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] using hv
    have heq : (Module.End.toContinuousLinearMap E)
        ((f - ζ • 1) ^ Module.finrank ℂ E) =
        (T - ζ • 1) ^ Module.finrank ℂ E := by
      simp only [map_pow, map_sub, map_smul, map_one]
      rfl
    rw [← heq]
    exact (show ((f - ζ • 1) ^ Module.finrank ℂ E) v = 0 by
      simpa only [Module.End.genEigenspace_nat, LinearMap.mem_ker] using hv')
  · simp only [map_zero]
    exact tendsto_const_nhds
  · intro u v hu hv
    simpa only [map_add, zero_add] using hu.add hv

omit [CompleteSpace E] in
theorem stable_complex_unit [FiniteDimensional ℂ E] (T : E →L[ℂ] E)
    (hstable : ∀ ζ, Module.End.HasEigenvalue T.toLinearMap ζ → 0 < ζ.re) :
    IsUnit T := by
  have hu : IsUnit T.toLinearMap := by
    apply spectrum.isUnit_of_zero_notMem ℂ
    intro hzero
    have hp := hstable 0 (Module.End.HasEigenvalue.of_mem_spectrum hzero)
    exact lt_irrefl 0 hp
  exact hu.map (Module.End.toContinuousLinearMap E).toAlgHom

end
end MindFormal.A695LearningValue
