import MindFormal.Tools.RefractoryOccupation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
set_option linter.style.header false

/-! The quantitative transfer from sign occupation to the existing
refractory native count. Sublinearity of the zero error is explicit;
these theorems alone do not establish it for Brownian paths. -/

namespace MindFormal.RefractoryOccupation
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal

/-- Sublinear preceding-zero error makes pause-weighted native rate
and sign occupation fraction asymptotically equal at all real horizons. -/
theorem rate_difference_tendsto_zero {x : ℝ≥0 → ℝ} (hc : Continuous x) (h0 : 0 ≤ x 0)
    {θ : ℝ≥0} (hθ : 0 < θ)
    (hz : Tendsto (fun H : ℝ ↦ BrownianOccupation.zeroTime (fun t ↦ x t.toNNReal) θ H / H)
      atTop (𝓝 0)) :
    Tendsto (fun H : ℝ ↦ (θ : ℝ) * count x θ H.toNNReal / H -
      BrownianOccupation.positiveTime (fun t ↦ x t.toNNReal) H / H) atTop (𝓝 0) := by
  have hbound : ∀ᶠ H : ℝ in atTop,
      0 ≤ (θ : ℝ) * count x θ H.toNNReal / H -
        BrownianOccupation.positiveTime (fun t ↦ x t.toNNReal) H / H ∧
      (θ : ℝ) * count x θ H.toNNReal / H -
        BrownianOccupation.positiveTime (fun t ↦ x t.toNNReal) H / H ≤
          θ / H + BrownianOccupation.zeroTime (fun t ↦ x t.toNNReal) θ H / H := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    have h := comparison hc h0 hθ H.toNNReal
    rw [Real.coe_toNNReal _ hH.le] at h
    constructor
    · simpa only [sub_div] using (div_nonneg h.1 hH.le)
    · simpa only [sub_div, add_div] using (div_le_div_of_nonneg_right h.2 hH.le)
  have hlim : Tendsto (fun H : ℝ ↦ (θ : ℝ) / H +
      BrownianOccupation.zeroTime (fun t ↦ x t.toNNReal) θ H / H) atTop (𝓝 0) := by
    simpa only [add_zero, id_eq] using ((tendsto_const_nhds.div_atTop tendsto_id).add hz)
  exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) hlim

/-- Along any horizons tending to infinity, convergence of the
occupation fraction transfers to the corresponding native event rate.
The same path, count and positive pause occur on both sides. -/
theorem rate_tendsto_of_occupation {x : ℝ≥0 → ℝ} (hc : Continuous x) (h0 : 0 ≤ x 0)
    {θ : ℝ≥0} (hθ : 0 < θ)
    (hz : Tendsto (fun H : ℝ ↦ BrownianOccupation.zeroTime (fun t ↦ x t.toNNReal) θ H / H)
      atTop (𝓝 0))
    {ι : Type*} {l : Filter ι} {H : ι → ℝ} (hH : Tendsto H l atTop) {a : ℝ}
    (ha : Tendsto (fun i ↦ BrownianOccupation.positiveTime (fun t ↦ x t.toNNReal) (H i) / H i)
      l (𝓝 a)) :
    Tendsto (fun i ↦ (count x θ (H i).toNNReal : ℝ) / H i) l (𝓝 (a / θ)) := by
  have hd := (rate_difference_tendsto_zero hc h0 hθ hz).comp hH
  have hsum := hd.add ha
  have hrate : Tendsto (fun i ↦ (θ : ℝ) * count x θ (H i).toNNReal / H i) l (𝓝 a) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hsum
  have hθ0 : (θ : ℝ) ≠ 0 := ne_of_gt hθ
  convert hrate.div_const (θ : ℝ) using 1
  funext i
  field_simp

private theorem limits_add_vanishing {u d : ℝ → ℝ}
    (hu0 : ∀ᶠ H in atTop, 0 ≤ u H) (hu1 : ∀ᶠ H in atTop, u H ≤ 1)
    (hd : Tendsto d atTop (𝓝 0))
    (hi : liminf u atTop = 0) (hs : limsup u atTop = 1) :
    liminf (u + d) atTop = 0 ∧ limsup (u + d) atTop = 1 := by
  have hul := isBoundedUnder_of_eventually_ge hu0
  have huu := isBoundedUnder_of_eventually_le hu1
  have hdl := hd.isBoundedUnder_ge
  have hdu := hd.isBoundedUnder_le
  have h1 := le_liminf_add hul huu hdl hdu.isCobounded_flip
  have h2 := liminf_add_le hdl hdu hul huu.isCobounded_flip
  have h3 := le_limsup_add huu hul.isCobounded_flip hdu hdl
  have h4 := limsup_add_le hul huu hdl.isCobounded_flip hdu
  rw [hi, hd.liminf_eq] at h1
  rw [hd.limsup_eq, hi, add_comm d u] at h2
  rw [hs, hd.liminf_eq] at h3
  rw [hs, hd.limsup_eq] at h4
  constructor <;> linarith

/-- Both extremal physical-time rates transfer from occupation on the
same continuous path, once its zero error is sublinear. The two
occupation limits and the zero-error limit are explicit hypotheses;
the Brownian proofs of these inputs are separate obligations. -/
theorem rate_limits_of_occupation {x : ℝ≥0 → ℝ} (hc : Continuous x) (h0 : 0 ≤ x 0)
    {θ : ℝ≥0} (hθ : 0 < θ)
    (hz : Tendsto (fun H : ℝ ↦ BrownianOccupation.zeroTime (fun t ↦ x t.toNNReal) θ H / H)
      atTop (𝓝 0))
    (hi : liminf (fun H : ℝ ↦
      BrownianOccupation.positiveTime (fun t ↦ x t.toNNReal) H / H) atTop = 0)
    (hs : limsup (fun H : ℝ ↦
      BrownianOccupation.positiveTime (fun t ↦ x t.toNNReal) H / H) atTop = 1) :
    liminf (fun H : ℝ ↦ (count x θ H.toNNReal : ℝ) / H) atTop = 0 ∧
    limsup (fun H : ℝ ↦ (count x θ H.toNNReal : ℝ) / H) atTop = 1 / (θ : ℝ) := by
  let u : ℝ → ℝ := fun H ↦ BrownianOccupation.positiveTime (fun t ↦ x t.toNNReal) H / H
  let r : ℝ → ℝ := fun H ↦ (θ : ℝ) * count x θ H.toNNReal / H
  let d : ℝ → ℝ := fun H ↦ r H - u H
  have hu0 : ∀ᶠ H in atTop, 0 ≤ u H := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact div_nonneg (BrownianOccupation.duration_nonneg _ _) hH.le
  have hu1 : ∀ᶠ H in atTop, u H ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact (div_le_one hH).mpr (BrownianOccupation.duration_le hH.le)
  have hd : Tendsto d atTop (𝓝 0) := rate_difference_tendsto_zero hc h0 hθ hz
  have heq : u + d = r := by ext H; dsimp [u, d, r]; ring
  have hlimits := limits_add_vanishing hu0 hu1 hd hi hs
  rw [heq] at hlimits
  have hru : IsBoundedUnder (· ≤ ·) atTop r := by
    rw [← heq]
    exact isBoundedUnder_le_add (isBoundedUnder_of_eventually_le hu1) hd.isBoundedUnder_le
  have hrl : IsBoundedUnder (· ≥ ·) atTop r := by
    rw [← heq]
    exact isBoundedUnder_ge_add (isBoundedUnder_of_eventually_ge hu0) hd.isBoundedUnder_ge
  let f := OrderIso.divRight₀ (θ : ℝ) (show (0 : ℝ) < θ from hθ)
  have hfru : IsBoundedUnder (· ≤ ·) atTop (fun H ↦ f (r H)) := by
    obtain ⟨b, hb⟩ := hru
    exact ⟨f b, hb.mono fun H h ↦ f.monotone h⟩
  have hfrl : IsBoundedUnder (· ≥ ·) atTop (fun H ↦ f (r H)) := by
    obtain ⟨b, hb⟩ := hrl
    exact ⟨f b, hb.mono fun H h ↦ f.monotone h⟩
  have hli := f.liminf_apply hrl hru.isCobounded_flip hfrl hfru.isCobounded_flip
  have hls := f.limsup_apply hru hrl.isCobounded_flip hfru hfrl.isCobounded_flip
  have hre : (fun H ↦ f (r H)) = (fun H : ℝ ↦ (count x θ H.toNNReal : ℝ) / H) := by
    ext H
    change ((θ : ℝ) * count x θ H.toNNReal / H) / θ = _
    field_simp
  rw [hlimits.1, hre] at hli
  rw [hlimits.2, hre] at hls
  exact ⟨hli.symm.trans (by simp [f]), hls.symm⟩

end
end MindFormal.RefractoryOccupation
