import MindFormal.Tools.ReceiptTiming.Transfers

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

def AllTimingTransfers (H : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ Δ : ℝ → ℝ, IntervalIntegrable Δ volume 0 H → cumulative Δ H = 0 →
    (∀ t ∈ Icc 0 H, cumulative Δ t ≤ 0) →
    0 ≤ ∫ t in (0:ℝ)..H, w t*Δ t

theorem monotone_derivative_ae {H : ℝ} {w : ℝ → ℝ}
    (hw : MonotoneOn w (Icc 0 H)) :
    ∀ᵐ t, t ∈ Icc 0 H → 0 ≤ deriv w t := by
  filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne H] with t ht0 htH ht
  have h0t : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
  have htH' : t < H := lt_of_le_of_ne ht.2 htH
  have hd := hw.derivWithin_nonneg (x := t)
  rwa [derivWithin_of_mem_nhds (Icc_mem_nhds h0t htH')] at hd

/-- W2.3 is an exact iff at its matched, absolutely continuous scalar weight
scope. Its necessary direction uses the explicit equal-area box transfer,
whose two physical receipt arms have strictly positive common baseline 2. -/
theorem timing_iff {H : ℝ} (hH : 0 ≤ H) (w : ℝ → ℝ)
    (hw : AbsolutelyContinuousOnInterval w 0 H) :
    AllTimingTransfers H w ↔ MonotoneOn w (Icc 0 H) := by
  constructor
  · intro hall
    by_contra hn
    obtain ⟨p,q,δ,hp,hδ,horder,hend,hnegative⟩ :=
      exists_countertransfer w (by simpa [uIcc_of_le hH] using hw.continuousOn) hn
    have hpq : p ≤ q := by linarith
    have hnonnegative := hall (fun s ↦ packet q (q+δ) s-packet p (p+δ) s)
      ((packet_integrable q (q+δ)).sub (packet_integrable p (p+δ))).intervalIntegrable
      (packet_transfer_total hp hδ.le hpq hend)
      (fun t ht ↦ packet_transfer_cumulative hp hpq ht.1)
    exact not_lt_of_ge hnonnegative hnegative
  · intro hmono Δ hΔ htotal hJ
    exact timing_nonnegative hH w Δ hw hΔ htotal (monotone_derivative_ae hmono) hJ

/-- Exact size and strictness: positive-measure overlap of positive weight
derivative with negative cumulative transfer yields a strict improvement.
The measure statement is the support of their product, permitting AC weights. -/
theorem timing_strict {H : ℝ} (hH : 0 ≤ H) (w Δ : ℝ → ℝ)
    (hw : AbsolutelyContinuousOnInterval w 0 H)
    (hΔ : IntervalIntegrable Δ volume 0 H) (htotal : cumulative Δ H = 0)
    (hw' : ∀ᵐ t, t ∈ Icc 0 H → 0 ≤ deriv w t)
    (hJ : ∀ t ∈ Icc 0 H, cumulative Δ t ≤ 0)
    (hoverlap : 0 < (volume.restrict (Ioc 0 H))
      (Function.support (fun t ↦ -(deriv w t*cumulative Δ t)))) :
    0 < ∫ t in (0:ℝ)..H, w t*Δ t := by
  have hJAC := hΔ.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hi := (hw.intervalIntegrable_deriv.mul_continuousOn hJAC.continuousOn).neg
  rw [timing_parts w Δ hw hΔ htotal,← intervalIntegral.integral_neg,
    intervalIntegral.integral_of_le hH]
  apply (integral_pos_iff_support_of_nonneg_ae ?_ hi.1).2 hoverlap
  filter_upwards [ae_restrict_of_ae hw',ae_restrict_mem measurableSet_Ioc] with t ht htH
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (ht ⟨htH.1.le,htH.2⟩) (hJ t ⟨htH.1.le,htH.2⟩))

end
end MindFormal.ReceiptTiming
