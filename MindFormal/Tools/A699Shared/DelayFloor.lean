import MindFormal.Tools.A699Shared.BrownianPathLaw
import MindFormal.Tools.A699Shared.ScalarRestriction
import MindFormal.Tools.A617Settling.ScalarWindow
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem scalar_driver_congr {H : ℝ} {hH : 0 ≤ H}
    {x w v : C(HorizonTime H, ℝ)} {f : ℝ → ℝ} (hx : ScalarDynamics hH x w f)
    (hv : ∀ t, v t - v ⟨0, le_rfl, hH⟩ = w t - w ⟨0, le_rfl, hH⟩) :
    ScalarDynamics hH x v f := by
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  exact ⟨hx.integrable, ⟨k, hk0, hkm, hkf, fun t ↦ by rw [hv]; exact hke t⟩,
    hx.nonnegative⟩

theorem scalar_delay_window {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (x target : ℝ≥0 → Ω → ℝ)
    (hxc : ∀ ω, Continuous fun t ↦ x t ω) (ν : ℝ≥0) (χ : ℝ) (d H : ℝ≥0) (ω : Ω)
    (hx : ScalarDynamics (d + H).coe_nonneg
      (restrictScalar ((d + H : ℝ≥0) : ℝ) (fun t ↦ x t ω) (hxc ω))
      (restrictScalar ((d + H : ℝ≥0) : ℝ) (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
      (fun t ↦ ν * (target t.toNNReal ω - x t.toNNReal ω))) :
    ScalarDynamics H.coe_nonneg
      (restrictScalar H (fun t ↦ x (d + t) ω)
        ((hxc ω).comp (continuous_const.add continuous_id)))
      (ReflectedOU.loadedPath (W := fun t ω ↦ W (d + t) ω - W d ω) χ
        (fun ω ↦ ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const) H ω)
      (fun s ↦ ν * (target (d + s.toNNReal) ω -
        (restrictScalar H (fun t ↦ x (d + t) ω)
          ((hxc ω).comp (continuous_const.add continuous_id))).IccExtend H.coe_nonneg s)) := by
  let τ := A617Settling.windowTime (H := ((d + H : ℝ≥0) : ℝ)) d H d.coe_nonneg
    (by simp only [NNReal.coe_add, le_refl])
  have hw := A617Settling.scalar_window (d + H).coe_nonneg H.coe_nonneg _ _ _ hx
    d d.coe_nonneg (by simp only [NNReal.coe_add, le_refl])
  have hxe : (restrictScalar ((d + H : ℝ≥0) : ℝ) (fun t ↦ x t ω) (hxc ω)).comp τ =
      restrictScalar H (fun t ↦ x (d + t) ω)
        ((hxc ω).comp (continuous_const.add continuous_id)) := by
    ext t
    change x ((d : ℝ) + t).toNNReal ω = x (d + t.val.toNNReal) ω
    rw [Real.toNNReal_add d.coe_nonneg t.property.1, Real.toNNReal_coe]
  change ScalarDynamics _ ((restrictScalar _ _ _).comp τ) _ _ at hw
  rw [hxe] at hw
  apply (scalar_driver_congr hw ?_).congr_forcing
  · intro s hs
    dsimp only
    rw [Real.toNNReal_add d.coe_nonneg hs.1.le, Real.toNNReal_coe,
      ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ⟨hs.1.le, hs.2.le⟩]
    rfl
  · intro t
    change χ * ((W (d + ⟨t, t.property.1⟩) ω - W d ω) -
        (W (d + 0) ω - W d ω)) -
        χ * ((W (d + 0) ω - W d ω) - (W (d + 0) ω - W d ω)) =
      χ * W ((d : ℝ) + t).toNNReal ω - χ * W ((d : ℝ) + 0).toNNReal ω
    rw [Real.toNNReal_add d.coe_nonneg t.property.1, Real.toNNReal_coe]
    have ht : (⟨t, t.property.1⟩ : ℝ≥0) = t.val.toNNReal :=
      Subtype.ext (Real.coe_toNNReal _ t.property.1).symm
    simp only [ht, add_zero, Real.toNNReal_coe]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Takes an original Brownian-driven scalar reflected equation with any
nonnegative random entering activity and the full nonnegative adapted
target. Provides the actual zero-target, zero-start passage probability as
a strictly positive lower bound at every deterministic delay. The same
constant applies to the complete delayed process; no conditioning on a
favorable target path or independence of the entering state is used.
Consequently its passage read cannot tend to zero. Native consumers use
the constant-norm adapter to obtain the equation and Brownian law. -/
theorem delay_uniform_passage_floor {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W μ)
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t ↦ W t ω)
    {ν : ℝ≥0} (hν : 0 < ν) {χ : ℝ} (hχ : 0 < χ)
    {H : ℝ≥0} (hH : 0 < H) {α : ℝ} (hα : 0 < α)
    (x target : ℝ≥0 → Ω → ℝ) (hxc : ∀ ω, Continuous fun t ↦ x t ω)
    (hx : ∀ᵐ ω ∂μ, ∀ L : ℝ≥0, ScalarDynamics L.coe_nonneg
      (restrictScalar L (fun t ↦ x t ω) (hxc ω))
      (restrictScalar L (fun t ↦ χ * W t ω) ((hc ω).const_mul χ))
      (fun t ↦ ν * (target t.toNNReal ω - x t.toNNReal ω)))
    (htarget : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ target t ω) :
    0 < zeroTargetPassage (μ := μ) ν χ hc H α ∧
    (∀ d : ℝ≥0, zeroTargetPassage (μ := μ) ν χ hc H α ≤
      μ.real {ω | ∃ s : ℝ≥0, s ≤ H ∧ α ≤ x (d + s) ω}) ∧
    ¬ Tendsto (fun d : ℝ≥0 ↦ μ.real {ω | ∃ s : ℝ≥0, s ≤ H ∧ α ≤ x (d + s) ω})
      atTop (𝓝 0) := by
  have hp := zeroTargetPassage_pos hW hm hc hν hχ hH hα
  have hb (d : ℝ≥0) : zeroTargetPassage (μ := μ) ν χ hc H α ≤
      μ.real {ω | ∃ s : ℝ≥0, s ≤ H ∧ α ≤ x (d + s) ω} := by
    let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ W (d + t) ω - W d ω
    have hV := hW.shift d
    have hmV (t) : Measurable (V t) := (hm _).sub (hm _)
    have hcV (ω) : Continuous fun t ↦ V t ω :=
      ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    rw [zeroTargetPassage_eq hW hV hm hmV hc hcV ν χ H α]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hx, htarget] with ω hxω htω
    intro hh
    obtain ⟨t, ht⟩ := (compactFirstHit_horizon_iff H α _).mp hh
    refine ⟨t.val.toNNReal, Real.toNNReal_le_iff_le_coe.mpr t.property.2, ?_⟩
    have hw := scalar_delay_window hc x target hxc ν χ d H ω (hxω (d + H))
    exact ht.trans (zero_target_le H.coe_nonneg ν _ _
      (fun s ↦ target (d + s.toNNReal) ω) hw (fun s ↦ htω _) t)
  refine ⟨hp, hb, fun hz ↦ ?_⟩
  have hh : zeroTargetPassage (μ := μ) ν χ hc H α ≤ 0 :=
    ge_of_tendsto hz (.of_forall hb)
  exact (not_le_of_gt hp) hh

end
end MindFormal.A699Shared
