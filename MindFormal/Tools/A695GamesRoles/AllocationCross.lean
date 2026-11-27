import MindFormal.Tools.A695GamesRoles.BlockAllocation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration
open A617Transaction.HeldGaussian
open scoped NNReal BigOperators InnerProductSpace

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem joint_integral_covariance (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f g : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H))) :
    cov[itoVec hB H (fun j ↦ deterministicLp H (f j)),
      itoVec hB H (fun j ↦ deterministicLp H (g j)); μ] =
        ∑ j, ⟪f j, g j⟫_ℝ := by
  classical
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),
    integral_itoVec_zero, integral_itoVec_zero]
  simp only [zero_mul, sub_zero]
  have hi : (∫ ω, itoVec hB H (fun j ↦ deterministicLp H (f j)) ω *
      itoVec hB H (fun j ↦ deterministicLp H (g j)) ω ∂μ) =
      ⟪itoVec hB H (fun j ↦ deterministicLp H (f j)),
        itoVec hB H (fun j ↦ deterministicLp H (g j))⟫_ℝ := by
    rw [L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  dsimp only [Pi.mul_apply]
  rw [hi, itoVec, itoVec, sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [ito_inner, ite_eq_left rfl, (deterministicLp H).inner_map_map]
  · intro k _ hkj
    rw [ito_inner, ite_eq_right (Ne.symm hkj)]
  · intro h
    exact (h (Finset.mem_univ j)).elim

def allocationCross {Mode : Type*} [Fintype Mode] (rate : Mode → ℝ)
    (H : ℝ≥0) (P Q : Mode → J → ℝ) : ℝ :=
  ∑ i, ∑ k, exposureIntegral H (rate i+rate k) * ∑ j, P i j*Q k j

/-- Polarization on the original finite Brownian family keeps every
cross-block term, including orthogonal modes of rate zero. -/
theorem allocation_cross_covariance {Mode : Type*} [Fintype Mode]
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (rate : Mode → ℝ) (nonnegative : ∀ i, 0 ≤ rate i)
    (P Q : Mode → J → ℝ) :
    cov[itoVec hB H (fun j ↦ deterministicLp H (allocationRow rate nonnegative H P j)),
      itoVec hB H (fun j ↦ deterministicLp H (allocationRow rate nonnegative H Q j)); μ] =
        allocationCross rate H P Q := by
  rw [joint_integral_covariance]
  unfold allocationRow allocationCross
  simp_rw [sum_inner, inner_sum, expWeightLp_inner]
  calc
    _ = ∑ i, ∑ k, ∑ j,
        P i j*Q k j*exposureIntegral H (rate i+rate k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem entering_cross_covariance {I : Type*} [Fintype I]
    (v : I → Ω → ℝ) (square : ∀ i, MemLp (v i) 2 μ) (L M : I → ℝ) :
    cov[fun ω ↦ ∑ i, L i*v i ω, fun ω ↦ ∑ k, M k*v k ω; μ] =
      ∑ i, ∑ k, L i*cov[v i,v k; μ]*M k := by
  rw [covariance_fun_sum_left (fun i ↦ (square i).const_mul _)
    (memLp_finsetSum _ (fun k _ ↦ (square k).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [covariance_fun_sum_right (fun k ↦ (square k).const_mul _) ((square i).const_mul _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

theorem affine_cross_covariance {Mode : Type*} [Fintype Mode]
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (rate : Mode → ℝ) (nonnegative : ∀ i, 0 ≤ rate i)
    (P Q : Mode → J → ℝ) (Z W : Ω → ℝ)
    (knownZ : Measurable[ℱ 0] Z) (knownW : Measurable[ℱ 0] W)
    (squareZ : MemLp Z 2 μ) (squareW : MemLp W 2 μ) (d e : ℝ) :
    let U := itoVec hB H (fun j ↦ deterministicLp H (allocationRow rate nonnegative H P j))
    let V := itoVec hB H (fun j ↦ deterministicLp H (allocationRow rate nonnegative H Q j))
    cov[fun ω ↦ d+Z ω+U ω, fun ω ↦ e+W ω+V ω; μ] =
      cov[Z,W; μ]+allocationCross rate H P Q := by
  intro U V
  have su : MemLp U 2 μ := Lp.memLp _
  have sv : MemLp V 2 μ := Lp.memLp _
  have hi : IndepFun Z V μ := itoVec_deterministic_indep_start hB H knownZ _
  have hj : IndepFun W U μ := itoVec_deterministic_indep_start hB H knownW _
  have heZ : (fun ω ↦ d+Z ω+U ω) = fun ω ↦ d+(Z ω+U ω) := by funext ω; ring
  have heW : (fun ω ↦ e+W ω+V ω) = fun ω ↦ e+(W ω+V ω) := by funext ω; ring
  rw [heZ, heW]
  have hc := covariance_const_add_left (Y := fun ω ↦ e+(W ω+V ω))
    ((squareZ.add su).integrable (by norm_num)) d
  have hd := covariance_const_add_right (X := fun ω ↦ Z ω+U ω)
    ((squareW.add sv).integrable (by norm_num)) e
  dsimp only [Pi.add_apply] at hc hd
  rw [hc]
  change cov[fun ω ↦ Z ω+U ω, fun ω ↦ e+(W ω+V ω); μ] = _
  rw [hd]
  change cov[Z+(U : Ω → ℝ),W+(V : Ω → ℝ); μ] = _
  rw [covariance_add_left squareZ su (squareW.add sv),
    covariance_add_right squareZ squareW sv, covariance_add_right su squareW sv,
    hi.covariance_eq_zero squareZ sv,
    covariance_comm (U : Ω → ℝ) W, hj.covariance_eq_zero squareW su,
    allocation_cross_covariance]
  ring

end
end MindFormal.A695GamesRoles
