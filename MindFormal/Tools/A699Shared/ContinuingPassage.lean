import MindFormal.Tools.A699Shared.IntervalUpcross
import MindFormal.Tools.A699Shared.ScalarRestriction
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Takes one Brownian driver and the actual reflected scalar integral
equations on all finite horizons, at a fixed positive loading and with any
nonnegative adapted target. Provides almost surely arbitrarily late strict
upcrossings. The proof restricts the existing equation to unit intervals;
it never resets the entering state or conditions on a successful future.
Consumers instantiate these equations using the original constant-norm
native innovation adapter. Random initial values need no moment bound. -/
theorem ae_continuing_upcross {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ)
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t ↦ W t ω)
    (ν : ℝ≥0) {χ : ℝ} (hχ : 0 < χ) (α : ℝ)
    (x target : ℝ≥0 → Ω → ℝ) (hxc : ∀ ω, Continuous fun t ↦ x t ω)
    (hx : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0,
      ScalarDynamics H.coe_nonneg (restrictScalar H (fun t ↦ x t ω) (hxc ω))
        (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
        (fun t ↦ ν * (target t.toNNReal ω - x t.toNNReal ω)))
    (htarget : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ target t ω) :
    ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0, s ≤ t ∧ α < x t ω := by
  have hf := ae_frequently_unit_increment hW hm hc (α * (1 + ν) / χ)
  filter_upwards [hx, htarget, hf] with ω he hT hfω
  intro s
  obtain ⟨m, hm⟩ := exists_nat_gt s
  obtain ⟨n, hmn, hn⟩ := (frequently_atTop.mp hfω) m
  let H : ℝ≥0 := (n : ℝ≥0) + 1
  let a : HorizonTime (H : ℝ) := ⟨n, by positivity, by simp [H]⟩
  let b : HorizonTime (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  have hxe : ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ x t ω) (hxc ω))
      (restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
      (fun t ↦ ν * (target t.toNNReal ω -
        (restrictScalar H (fun u ↦ x u ω) (hxc ω)).IccExtend H.coe_nonneg t)) := by
    apply (he H).congr_forcing
    intro t ht
    dsimp only
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨ht.1.le, ht.2.le⟩]
    rfl
  have hi : α * (1 + ν * ((b : ℝ) - a)) <
      restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ) b -
        restrictScalar H (fun t ↦ χ * W t ω) ((hc ω).const_mul χ) a := by
    have h := (div_lt_iff₀ hχ).mp hn
    change α * (1 + ν * ((H : ℝ) - n)) <
      χ * W (H : ℝ).toNNReal ω - χ * W (n : ℝ).toNNReal ω
    simpa [H, mul_sub, mul_comm] using h
  obtain ⟨t, ht, hxt⟩ := upcross_between H.coe_nonneg ν α _ _
    (fun t ↦ target t.toNNReal ω) hxe a b (by
      change (n : ℝ) ≤ (H : ℝ)
      simp [H])
    (fun t _ ↦ hT t.val.toNNReal) hi
  refine ⟨t.val.toNNReal, ?_, hxt⟩
  have hsn : s ≤ (n : ℝ≥0) := hm.le.trans (by exact_mod_cast hmn)
  apply hsn.trans
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ t.property.1]
  exact ht.1

/-- The event of permanent nonawareness after any finite, even
path-dependent, time is null. This is a consequence of actual repeated
upcrossings, not a declaration that the native process is Markov. -/
theorem eventually_unaware_null {x : ℝ≥0 → Ω → ℝ} {α : ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ s : ℝ≥0, ∃ t : ℝ≥0, s ≤ t ∧ α < x t ω) :
    μ {ω | ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t → x t ω ≤ α} = 0 := by
  have hn : ∀ᵐ ω ∂μ, ¬ ∃ s : ℝ≥0, ∀ t : ℝ≥0, s ≤ t → x t ω ≤ α := by
    filter_upwards [h] with ω hω
    rintro ⟨s, hs⟩
    obtain ⟨t, hst, ht⟩ := hω s
    exact (not_lt_of_ge (hs t hst)) ht
  simpa only [not_not] using ae_iff.mp hn

end
end MindFormal.A699Shared
