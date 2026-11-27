import MindFormal.Tools.GroupsWorld.StagedLocalization
import MindFormal.Tools.GroupsWorld.SelectiveClamp
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! Partial state caps turn bounded-base growth into the two-stage
nonexplosion theorem, without bounding the signed learned coordinates. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
open ItoFiltration

variable {Ω I K J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Fintype K]
  {ℱ : Filtration ℝ≥0 mΩ}

namespace HSLocalCoeff

def capBase (c : HSLocalCoeff ℱ I J) (e : K → I) (R : ℝ≥0) :
    HSLocalCoeff ℱ I J where
  drift z x := c.drift z (selectiveClamp e R x)
  amp z x := c.amp z (selectiveClamp e R x)
  drift_meas x := c.drift_meas _
  amp_meas x := c.amp_meas _
  lip := c.lip
  drift_lip S z := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx' : selectiveClamp e R x ∈ Metric.closedBall 0 S :=
      mem_closedBall_zero_iff.mpr ((selectiveClamp_norm_le e R x).trans
        (mem_closedBall_zero_iff.mp hx))
    have hy' : selectiveClamp e R y ∈ Metric.closedBall 0 S :=
      mem_closedBall_zero_iff.mpr ((selectiveClamp_norm_le e R y).trans
        (mem_closedBall_zero_iff.mp hy))
    exact ((c.drift_lip S z).dist_le_mul _ hx' _ hy').trans
      (mul_le_mul_of_nonneg_left
        (by simpa using (selectiveClamp_lipschitz e R).dist_le_mul x y) (c.lip S).coe_nonneg)
  amp_lip S z := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx' : selectiveClamp e R x ∈ Metric.closedBall 0 S :=
      mem_closedBall_zero_iff.mpr ((selectiveClamp_norm_le e R x).trans
        (mem_closedBall_zero_iff.mp hx))
    have hy' : selectiveClamp e R y ∈ Metric.closedBall 0 S :=
      mem_closedBall_zero_iff.mpr ((selectiveClamp_norm_le e R y).trans
        (mem_closedBall_zero_iff.mp hy))
    exact ((c.amp_lip S z).dist_le_mul _ hx' _ hy').trans
      (mul_le_mul_of_nonneg_left
        (by simpa using (selectiveClamp_lipschitz e R).dist_le_mul x y) (c.lip S).coe_nonneg)
  K := c.K
  drift_zero z := by simpa only [selectiveClamp_zero] using c.drift_zero z
  amp_zero z := by simpa only [selectiveClamp_zero] using c.amp_zero z

theorem capBase_eq (c : HSLocalCoeff ℱ I J) (e : K → I) {R : ℝ≥0}
    {x : I → ℝ} (hx : ‖stateSelect e x‖ ≤ R) (z : ℝ≥0 × Ω) :
    (c.capBase e R).drift z x = c.drift z x ∧
      (c.capBase e R).amp z x = c.amp z x := by
  simp only [capBase, selectiveClamp_eq_of_norm_le e hx, and_self]

variable [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Local full-row regularity, linear base growth and linear total growth
on each bounded base suffice for a global reflected original-row realization. -/
theorem exists_realization_of_base_growth
    (c : HSLocalCoeff ℱ I J) (hB : BrownianFiltration μ ℱ B)
    (e : K → I) (mask : I → Bool) {T : ℝ≥0} {x₀ : Ω → I → ℝ}
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hx₀2 : MemLp x₀ 2 μ)
    {K₀ : ℝ≥0}
    (hb : ∀ z x, ‖stateSelect e (c.drift z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖))
    (ha : ∀ z x, ‖loadingSelect e (c.amp z x)‖ ≤ K₀ * (1 + ‖stateSelect e x‖))
    (hstage : ∀ R : ℝ≥0, ∃ L : ℝ≥0, ∀ z x, ‖stateSelect e x‖ ≤ R →
      ‖c.drift z x‖ ≤ L * (1 + ‖x‖) ∧ ‖c.amp z x‖ ≤ L * (1 + ‖x‖)) :
    Nonempty (c.Realization hB T (.floor mask) x₀) := by
  apply c.exists_realization_of_staged_growth hB e mask hnull hx₀ hx₀2
    (fun R ↦ c.capBase e R)
  · intro R z x hx
    exact c.capBase_eq e hx z
  · intro R
    obtain ⟨L, hL⟩ := hstage R
    refine ⟨L, ?_, ?_⟩ <;> intro z x
    · exact ((hL z _ (stateSelect_selectiveClamp_le e R x)).1).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (selectiveClamp_norm_le e R x)) L.coe_nonneg)
    · exact ((hL z _ (stateSelect_selectiveClamp_le e R x)).2).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (selectiveClamp_norm_le e R x)) L.coe_nonneg)
  · intro R z x
    exact (hb z _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (stateSelect_selectiveClamp_norm_le e R x)) K₀.coe_nonneg)
  · intro R z x
    exact (ha z _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (stateSelect_selectiveClamp_norm_le e R x)) K₀.coe_nonneg)

end HSLocalCoeff
end
end MindFormal.GroupsWorld
