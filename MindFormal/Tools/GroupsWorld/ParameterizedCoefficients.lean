import MindFormal.Tools.GroupsWorld.HilbertCutoff
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Locally Lipschitz primitive coefficient maps give uniformly local
random coefficients after substitution of bounded predictable parameters. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory Set
open scoped NNReal Topology

variable {Ω E I J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I]
  {ℱ : Filtration ℝ≥0 mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem exists_parameterized_coefficients
    (f : E × (I → ℝ) → I → ℝ) (g : E × (I → ℝ) → HilbertLoading I J)
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (p : ℝ≥0 × Ω → E) (hp : StronglyMeasurable[ℱ.predictable] p)
    (U : ℝ≥0) (hU : ∀ z, ‖p z‖ ≤ U) :
    ∃ c : HSLocalCoeff ℱ I J,
      (∀ z x, c.drift z x = f (p z, x)) ∧ (∀ z x, c.amp z x = g (p z, x)) := by
  have harg (R : ℝ≥0) (z : ℝ≥0 × Ω) (x : I → ℝ) (hx : ‖x‖ ≤ R) :
      (p z, x) ∈ Metric.closedBall (0 : E × (I → ℝ)) (U + R) := by
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨(hU z).trans (le_add_of_nonneg_right R.coe_nonneg),
      hx.trans (le_add_of_nonneg_left U.coe_nonneg)⟩
  have hLip : ∀ R : ℝ≥0, ∃ L : ℝ≥0,
      (∀ z, LipschitzOnWith L (fun x ↦ f (p z, x)) (Metric.closedBall 0 R)) ∧
      (∀ z, LipschitzOnWith L (fun x ↦ g (p z, x)) (Metric.closedBall 0 R)) := by
    intro R
    obtain ⟨Lf, hLf⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : E × (I → ℝ)) (U + R)) hf.locallyLipschitzOn
    obtain ⟨Lg, hLg⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : E × (I → ℝ)) (U + R)) hg.locallyLipschitzOn
    refine ⟨max Lf Lg, ?_, ?_⟩
    · intro z
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have h := hLf.dist_le_mul _ (harg R z x (mem_closedBall_zero_iff.mp hx))
        _ (harg R z y (mem_closedBall_zero_iff.mp hy))
      simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left Lf Lg)
        dist_nonneg)
    · intro z
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have h := hLg.dist_le_mul _ (harg R z x (mem_closedBall_zero_iff.mp hx))
        _ (harg R z y (mem_closedBall_zero_iff.mp hy))
      simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right Lf Lg)
        dist_nonneg)
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : E × (I → ℝ)) U)
    |>.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : E × (I → ℝ)) U)
    |>.exists_bound_of_continuousOn hg.continuous.continuousOn
  let K : ℝ≥0 := ⟨max 0 (max Mf Mg), le_max_left _ _⟩
  let c : HSLocalCoeff ℱ I J := {
    drift z x := f (p z, x)
    amp z x := g (p z, x)
    drift_meas x := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hf.continuous.measurable.comp (hp.measurable.prodMk measurable_const)
        |>.stronglyMeasurable
    amp_meas x := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hg.continuous.comp_stronglyMeasurable (hp.prodMk stronglyMeasurable_const)
    lip R := (hLip R).choose
    drift_lip R := (hLip R).choose_spec.1
    amp_lip R := (hLip R).choose_spec.2
    K := K
    drift_zero z := by
      have hz : (p z, (0 : I → ℝ)) ∈ Metric.closedBall (0 : E × (I → ℝ)) U := by
        simpa only [NNReal.coe_zero, add_zero] using harg 0 z 0 (by simp)
      exact (hMf _ hz).trans ((le_max_left Mf Mg).trans (le_max_right _ _))
    amp_zero z := by
      have hz : (p z, (0 : I → ℝ)) ∈ Metric.closedBall (0 : E × (I → ℝ)) U := by
        simpa only [NNReal.coe_zero, add_zero] using harg 0 z 0 (by simp)
      exact (hMg _ hz).trans ((le_max_right Mf Mg).trans (le_max_right _ _)) }
  exact ⟨c, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end
end MindFormal.GroupsWorld
