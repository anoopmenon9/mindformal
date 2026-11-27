import MindFormal.Tools.A699Shared.OUExponentialRate
import Mathlib.Topology.Order.LiminfLimsup
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Filter
open scoped Topology

theorem rate_sandwich {ι : Type*} {l : Filter ι} [l.NeBot]
    {f g h : ι → ℝ} {a b : ℝ} (hf : Tendsto f l (𝓝 a)) (hh : Tendsto h l (𝓝 b))
    (hfg : f ≤ᶠ[l] g) (hgh : g ≤ᶠ[l] h) :
    a ≤ liminf g l ∧ liminf g l ≤ limsup g l ∧ limsup g l ≤ b := by
  have hgb := hf.isBoundedUnder_ge.mono_ge hfg
  have hga := hh.isBoundedUnder_le.mono_le hgh
  refine ⟨?_, liminf_le_limsup hga hgb, ?_⟩
  · rw [← hf.liminf_eq]
    exact liminf_le_liminf hfg hf.isBoundedUnder_ge hga.isCobounded_flip
  · rw [← hh.limsup_eq]
    exact limsup_le_limsup hgh hgb.isCobounded_flip hh.isBoundedUnder_le

theorem ouMeanPotential_eventually_pos {ν T α x : ℝ} (hν : 0 < ν)
    (hT : 0 ≤ T) (hTα : T < α) (hx : 0 ≤ x) (hxα : x < α) :
    ∀ᶠ χ : ℝ in 𝓝[>] 0, 0 < ouMeanPotential ν χ T α x := by
  have hC := div_pos (ouGaussianLimit_pos (T := T) hν)
    (mul_pos hν (sub_pos.mpr hTα))
  have hp := (ouMeanPotential_small_noise hν hT hTα hx hxα).eventually (lt_mem_nhds hC)
  filter_upwards [hp, self_mem_nhdsWithin] with χ hp hχ
  have hχp : 0 < χ := hχ
  have hd : 0 < ouMeanPotential ν χ T α x / χ :=
    (mul_pos_iff_of_pos_right (Real.exp_pos _)).mp hp
  simpa only [div_mul_cancel₀ _ hχp.ne'] using mul_pos hd hχp

/-- SI6's exact lower/upper exponential rates for any mean function
between the proved constant-target means. Native clients obtain the
premise from `native_mean_barriers`, globally until the actual hit. -/
theorem ouMeanPotential_rate_barriers {ν lo hi α x : ℝ} (hν : 0 < ν)
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi < α) (hx : 0 ≤ x) (hxα : x < α)
    (m : ℝ → ℝ) (hm : ∀ᶠ χ : ℝ in 𝓝[>] 0,
      ouMeanPotential ν χ hi α x ≤ m χ ∧ m χ ≤ ouMeanPotential ν χ lo α x) :
    ν * (α - hi) ^ 2 ≤ liminf (fun χ : ℝ ↦ χ ^ 2 * Real.log (m χ)) (𝓝[>] 0) ∧
    liminf (fun χ : ℝ ↦ χ ^ 2 * Real.log (m χ)) (𝓝[>] 0) ≤
      limsup (fun χ : ℝ ↦ χ ^ 2 * Real.log (m χ)) (𝓝[>] 0) ∧
    limsup (fun χ : ℝ ↦ χ ^ 2 * Real.log (m χ)) (𝓝[>] 0) ≤ ν * (α - lo) ^ 2 := by
  have hp := ouMeanPotential_eventually_pos hν (hlo.trans hlohi) hhi hx hxα
  have hs : ∀ᶠ χ : ℝ in 𝓝[>] 0,
      χ ^ 2 * Real.log (ouMeanPotential ν χ hi α x) ≤ χ ^ 2 * Real.log (m χ) ∧
      χ ^ 2 * Real.log (m χ) ≤ χ ^ 2 * Real.log (ouMeanPotential ν χ lo α x) := by
    filter_upwards [hm, hp] with χ hm hp
    exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log hp hm.1) (sq_nonneg χ),
      mul_le_mul_of_nonneg_left (Real.log_le_log (hp.trans_le hm.1) hm.2) (sq_nonneg χ)⟩
  exact rate_sandwich (ouMeanPotential_exponential_rate hν (hlo.trans hlohi) hhi hx hxα)
    (ouMeanPotential_exponential_rate hν hlo (hlohi.trans_lt hhi) hx hxα)
    (hs.mono fun _ h ↦ h.1) (hs.mono fun _ h ↦ h.2)

end
end MindFormal.A699Shared
