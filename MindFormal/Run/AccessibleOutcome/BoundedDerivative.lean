import MindFormal.Run.AccessibleOutcome.Corridor
set_option linter.style.header false

namespace MindFormal.AccessibleOutcome
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20 RP17 / 03.19 OC17: a C1 proposed path has finite full
inverse-loading energy on a compact corridor. Its derivative bound comes
from compactness; the complete drift bound comes from physical primitive
regularity and the deterministic bounded empty-history input. -/
theorem Corridor.finiteEnergy_of_contDiff {D : PhysicalCouplingData H N n T Λ}
    {i : Fin N} (P : Corridor D i)
    (S : (Noisy N n T → ℝ) ≃L[ℝ] (Noisy N n T → ℝ))
    (hcd : ∀ c, ContDiff ℝ 1 (fun s ↦ P.state s c)) : P.FiniteEnergy S := by
  let v : ℝ → MindState (Fin N) n T Λ := fun t c ↦ deriv (fun s ↦ P.state s c) t
  have hv : Continuous v := continuous_pi fun c ↦ (hcd c).continuous_deriv_one
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hv.norm.continuousOn
  let g := quietForcing D P.path
  have hg : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
    (quietForcing_integrable D P.path P.physical).1.aestronglyMeasurable
  obtain ⟨U, hU, hub⟩ := D.world.bounded _ (emptyHistory_valid _)
  let B := fullBoxDriftBound D.data D.regular U ‖P.path‖
  have hgb (t : ℝ) (ht : t ∈ Ioc 0 (H : ℝ)) : ‖g t‖ ≤ B := by
    let a : HorizonTime (H : ℝ) := ⟨t, ht.1.le, ht.2⟩
    have hu : ‖D.world.input (emptyHistory (Fin N)) t‖ ≤ U := by
      simpa only [PhysicalWorld.input, max_eq_left ht.1.le] using hub t a.property
    have hun : 0 ≤ D.world.input (emptyHistory (Fin N)) t := by
      simpa only [PhysicalWorld.input, max_eq_left ht.1.le] using
        D.world.nonnegative _ (emptyHistory_valid _) t a.property
    change ‖assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0
      (P.path.IccExtend H.coe_nonneg t)‖ ≤ B
    rw [show P.path.IccExtend H.coe_nonneg t = P.path a from
      Set.IccExtend_val H.coe_nonneg P.path a]
    exact physicalDrift_box_bound D.data D.regular hU (norm_nonneg _)
      _ 0 (P.path a) hu (by simp) (ContinuousMap.norm_coe_le_norm P.path a)
      hun (by intro _; simp) (P.physical a).2
  let A := S.symm.toContinuousLinearMap.comp (noisyProjection (Λ := Λ))
  have hmeas : AEStronglyMeasurable (fun t ↦ A (v t - g t))
      (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
    A.continuous.comp_aestronglyMeasurable (hv.aestronglyMeasurable.sub hg)
  intro j
  let pr : (Noisy N n T → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  apply MemLp.of_bound (pr.continuous.comp_aestronglyMeasurable hmeas) (‖A‖ * (M + B))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hvt : ‖v t‖ ≤ M := hM ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
  change ‖A (v t - g t) j‖ ≤ _
  exact (norm_le_pi_norm _ j).trans ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hvt (hgb t ht))) (norm_nonneg A)))

end
end MindFormal.AccessibleOutcome
