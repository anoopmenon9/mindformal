import MindFormal.Tools.A699Shared.OUDowncross
import MindFormal.Tools.A699Shared.ScalarRestriction
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Takes the actual scalar reflected equations on all finite horizons,
their continuous original Brownian innovation with fixed nonzero loading,
and a uniform upper bound on the full target. Provides almost surely
arbitrarily late strict losses below every specified positive requirement.
Initial values may be random and need no moment bound. No independence of
the target, state, writers, or cut value is assumed: integer upper starts
and integer cuts form one countable full-measure comparison family. A Sol
consumer proves the primitive equations and target ceiling from its native
experiment, then reads perpetual survival as a subset of this null event. -/
theorem ae_bounded_target_loss {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ)
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t ↦ W t ω)
    {ν σ d α : ℝ} (hν : 0 ≤ ν) (hσ : σ ≠ 0) (hα : 0 < α)
    (x target : ℝ≥0 → Ω → ℝ) (hxc : ∀ ω, Continuous fun t ↦ x t ω)
    (hx : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0,
      ScalarDynamics H.coe_nonneg (restrictScalar H (fun t ↦ x t ω) (hxc ω))
        (restrictScalar H (fun t ↦ σ * W t ω) ((hc ω).const_mul σ))
        (fun t ↦ ν * (target t.toNNReal ω - x t.toNNReal ω)))
    (htarget : ∀ᵐ ω ∂μ, ∀ t, target t ω ≤ d) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0, s ≤ t ∧ x t ω < α := by
  have hOU (m q : ℕ) : ∀ᵐ ω ∂μ, ∃ t : ℝ≥0,
      ScalarExit.ouPath ν d q σ (fun u ω ↦ W ((m : ℝ≥0) + u) ω - W m ω) t ω ≤ α / 2 :=
    ae_ou_downcross (hW.shift m)
      (fun u ↦ (hm _).sub (hm _))
      (fun ω ↦ ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const)
      (fun ω ↦ by simp only [add_zero, sub_self]) hν hσ d q (α / 2)
  filter_upwards [hx, htarget, ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hOU m)]
    with ω he hT hhit
  have hnat (m : ℕ) : ∃ t : ℝ≥0, (m : ℝ≥0) ≤ t ∧ x t ω < α := by
    by_contra! hfail
    obtain ⟨q, hq⟩ := exists_nat_gt (x m ω)
    obtain ⟨t, ht⟩ := hhit m q
    have hcmp := positive_ou_comparison hν (fun s ↦ x s ω) (fun s ↦ W s ω)
      (hxc ω) (hc ω) (fun s ↦ target s ω) (he ((m : ℝ≥0) + t))
      (m : ℝ≥0) le_self_add (fun s hs ↦ hα.trans_le (hfail s hs.1))
      (fun s _ ↦ hT s) hq.le t le_rfl
    have hbelow : x ((m : ℝ≥0) + t) ω ≤ α / 2 := hcmp.trans ht
    have habove := hfail ((m : ℝ≥0) + t) le_self_add
    linarith
  intro s
  obtain ⟨m, hm⟩ := exists_nat_gt (s : ℝ)
  obtain ⟨t, hmt, ht⟩ := hnat m
  exact ⟨t, (show s ≤ (m : ℝ≥0) by exact_mod_cast hm.le).trans hmt, ht⟩

end
end MindFormal.A699Shared
