import MindFormal.Tools.ReceiptTiming.Timing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter

def packet (l r : ℝ) : ℝ → ℝ := (Ioc l r).indicator (fun _ ↦ 1)

theorem packet_integrable (l r : ℝ) : Integrable (packet l r) := by
  exact (integrableOn_const (ne_of_lt measure_Ioc_lt_top)).integrable_indicator measurableSet_Ioc

theorem packet_nonnegative (l r t : ℝ) : 0 ≤ packet l r t := by
  by_cases ht : t ∈ Ioc l r <;> simp [packet,ht]

theorem packet_le_one (l r t : ℝ) : packet l r t ≤ 1 := by
  by_cases ht : t ∈ Ioc l r <;> simp [packet,ht]

theorem packet_prefix {l r t : ℝ} (hl : 0 ≤ l) (ht : 0 ≤ t) :
    cumulative (packet l r) t = max (min r t-l) 0 := by
  unfold cumulative packet
  rw [intervalIntegral.integral_of_le ht,integral_indicator_const (1:ℝ) measurableSet_Ioc,
    measureReal_restrict_apply measurableSet_Ioc]
  simp only [smul_eq_mul,mul_one]
  rw [Ioc_inter_Ioc,max_eq_left hl,Real.volume_real_Ioc]

/-- An equal-area transfer between ordered intervals is a weak movement later.
This explicit primitive also handles gaps and dates inside either packet. -/
theorem packet_transfer_cumulative {p q δ t : ℝ} (hp : 0 ≤ p) (hq : p ≤ q)
    (ht : 0 ≤ t) :
    cumulative (fun s ↦ packet q (q+δ) s-packet p (p+δ) s) t ≤ 0 := by
  unfold cumulative
  rw [intervalIntegral.integral_sub (packet_integrable q (q+δ)).intervalIntegrable
    (packet_integrable p (p+δ)).intervalIntegrable]
  change cumulative (packet q (q+δ)) t-cumulative (packet p (p+δ)) t ≤ 0
  rw [packet_prefix (hp.trans hq) ht,packet_prefix hp ht]
  apply sub_nonpos.mpr
  apply max_le_max _ le_rfl
  grind

theorem packet_transfer_total {p q δ H : ℝ} (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hq : p ≤ q) (hH : q+δ ≤ H) :
    cumulative (fun s ↦ packet q (q+δ) s-packet p (p+δ) s) H = 0 := by
  have h0H : 0 ≤ H := by linarith
  unfold cumulative
  rw [intervalIntegral.integral_sub (packet_integrable q (q+δ)).intervalIntegrable
    (packet_integrable p (p+δ)).intervalIntegrable]
  change cumulative (packet q (q+δ)) H-cumulative (packet p (p+δ)) H = 0
  rw [packet_prefix (hp.trans hq) h0H,packet_prefix hp h0H,
    min_eq_left hH,min_eq_left (by linarith : p+δ ≤ H)]
  simp [max_eq_left hδ]

/-- Baseline 2 leaves both physical receipt arms strictly positive.
The signed difference is exactly the equal-area packet transfer. -/
theorem packet_positive_baseline (p q δ t : ℝ) :
    0 < 2+packet p (p+δ) t ∧ 0 < 2+packet q (q+δ) t ∧
    (2+packet q (q+δ) t)-(2+packet p (p+δ) t) =
      packet q (q+δ) t-packet p (p+δ) t := by
  have hp := packet_nonnegative p (p+δ) t
  have hq := packet_nonnegative q (q+δ) t
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem weighted_packet_integrable {H l r : ℝ} {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 H) :
    IntervalIntegrable (fun t ↦ w t*packet l r t) volume 0 H := by
  have he : (fun t ↦ w t*packet l r t) = (Ioc l r).indicator w := by
    ext t
    by_cases ht : t ∈ Ioc l r <;> simp [packet,ht]
  rw [he]
  exact ⟨hw.1.indicator measurableSet_Ioc,hw.2.indicator measurableSet_Ioc⟩

theorem weighted_packet {H l r : ℝ} (h0l : 0 ≤ l) (hlr : l ≤ r) (hrH : r ≤ H)
    (w : ℝ → ℝ) :
    (∫ t in (0:ℝ)..H, w t*packet l r t) = ∫ t in l..r, w t := by
  have he : (fun t ↦ w t*packet l r t) = (Ioc l r).indicator w := by
    ext t
    by_cases ht : t ∈ Ioc l r <;> simp [packet,ht]
  rw [he,intervalIntegral.integral_of_le (h0l.trans (hlr.trans hrH)),
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc h0l hrH),intervalIntegral.integral_of_le hlr]

/-- Necessity in W2.3, with actual equal-area nonnegative receipt arms:
continuity alone supplies earlier higher and later lower whole intervals. -/
theorem exists_countertransfer {H : ℝ} (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 H)) (hn : ¬ MonotoneOn w (Icc 0 H)) :
    ∃ p q δ : ℝ, 0 ≤ p ∧ 0 < δ ∧ p+δ ≤ q ∧ q+δ ≤ H ∧
      (∫ t in (0:ℝ)..H, w t*(packet q (q+δ) t-packet p (p+δ) t)) < 0 := by
  simp only [MonotoneOn,not_forall] at hn
  obtain ⟨p,hp,q,hq,hpq,hbad⟩ := hn
  have hbad' : w q < w p := lt_of_not_ge hbad
  have hpq' : p < q := by
    rcases hpq.eq_or_lt with he | he
    · subst q
      exact (lt_irrefl _ hbad').elim
    · exact he
  let e := (w p-w q)/4
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨rp,hrp,hwp⟩ := Metric.continuousWithinAt_iff.mp (hw p hp) e he
  obtain ⟨rq,hrq,hwq⟩ := Metric.continuousWithinAt_iff.mp (hw q hq) e he
  obtain ⟨δ,hδ,hδsmall⟩ := exists_between
    (lt_min hrp (lt_min hrq (by linarith : 0 < (q-p)/3)))
  have hδp : δ < rp := hδsmall.trans_le (min_le_left _ _)
  have hδq : δ < rq := hδsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδgap : δ < (q-p)/3 :=
    hδsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpδq : p+δ ≤ q-δ := by linarith
  have h0late : 0 ≤ q-δ := by linarith [hp.1]
  have hpδ : p ≤ p+δ := by linarith
  have hlateq : q-δ ≤ q := by linarith
  have h0H : 0 ≤ H := hp.1.trans (hpq.trans hq.2)
  have hwi : IntervalIntegrable w volume 0 H := hw.intervalIntegrable_of_Icc h0H
  have hIearly : IntervalIntegrable w volume p (p+δ) :=
    (hw.mono (Icc_subset_Icc hp.1 (by linarith [hq.2]))).intervalIntegrable_of_Icc hpδ
  have hIlate : IntervalIntegrable w volume (q-δ) q :=
    (hw.mono (Icc_subset_Icc h0late hq.2)).intervalIntegrable_of_Icc hlateq
  have hlow : (w p-e)*δ ≤ ∫ t in p..p+δ, w t := by
    have hb := intervalIntegral.integral_mono_on hpδ intervalIntegrable_const hIearly
      (f := fun _ ↦ w p-e) (fun t ht ↦ ?_)
    · simp only [intervalIntegral.integral_const,smul_eq_mul] at hb
      nlinarith
    · have htH : t ∈ Icc 0 H := ⟨hp.1.trans ht.1,by linarith [ht.2,hq.2]⟩
      have hdist : dist t p < rp := by
        rw [Real.dist_eq,abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2]
      have hb := (abs_lt.mp (hwp htH hdist)).1
      linarith
  have hupp : (∫ t in q-δ..q, w t) ≤ (w q+e)*δ := by
    have hb := intervalIntegral.integral_mono_on hlateq hIlate intervalIntegrable_const
      (g := fun _ ↦ w q+e) (fun t ht ↦ ?_)
    · simp only [intervalIntegral.integral_const,smul_eq_mul] at hb
      nlinarith
    · have htH : t ∈ Icc 0 H := ⟨h0late.trans ht.1,ht.2.trans hq.2⟩
      have hdist : dist t q < rq := by
        rw [Real.dist_eq,abs_of_nonpos (by linarith [ht.2])]
        linarith [ht.1]
      have hb := (abs_lt.mp (hwq htH hdist)).2
      linarith
  refine ⟨p,q-δ,δ,hp.1,hδ,hpδq,by linarith [hq.2],?_⟩
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (weighted_packet_integrable hwi)
    (weighted_packet_integrable hwi),weighted_packet h0late (by linarith) (by linarith [hq.2]),
    weighted_packet hp.1 hpδ (by linarith [hq.2])]
  have hqδ : q-δ+δ = q := by ring
  rw [hqδ]
  dsimp [e] at hlow hupp
  nlinarith

end
end MindFormal.ReceiptTiming
