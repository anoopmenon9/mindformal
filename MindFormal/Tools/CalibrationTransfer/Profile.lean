import MindFormal.Tools.CalibrationTransfer.Transfer
import MindFormal.Tools.CalibrationTransfer.Projection
set_option linter.style.header false

namespace MindFormal.CalibrationTransfer
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Deterministic finite-cell forcing; endpoint values do not affect the
reference integral equation. -/
def cellProfile (cut : ℕ → ℝ) (v : ℕ → ℝ) (K : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (Ioo (cut k) (cut (k + 1))).indicator (fun _ ↦ v k) s

theorem cellProfile_nonneg (cut : ℕ → ℝ) (v : ℕ → ℝ) (K : ℕ)
    (hv : ∀ k, 0 ≤ v k) (s : ℝ) : 0 ≤ cellProfile cut v K s := by
  exact Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ hv k) s

theorem cellProfile_integrable (cut : ℕ → ℝ) (v : ℕ → ℝ) (K : ℕ) (H : ℝ) :
    IntervalIntegrable (cellProfile cut v K) volume 0 H := by
  have hh : IntervalIntegrable
      (∑ k ∈ Finset.range K, (Ioo (cut k) (cut (k + 1))).indicator (fun _ ↦ v k))
      volume 0 H := by
    apply IntervalIntegrable.sum
    intro k _
    have hc : IntegrableOn (fun _ : ℝ ↦ v k) (uIoc 0 H) volume :=
      integrableOn_const (by rw [uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    exact intervalIntegrable_iff.mpr (hc.indicator measurableSet_Ioo)
  convert hh using 1
  ext s
  simp only [cellProfile, Finset.sum_apply]

theorem cellProfile_cell (cut : ℕ → ℝ) (ha : Monotone cut) (v : ℕ → ℝ)
    {K k : ℕ} (hk : k < K) {s : ℝ} (hs : s ∈ Ioo (cut k) (cut (k + 1))) :
    cellProfile cut v K s = v k := by
  unfold cellProfile
  rw [Finset.sum_eq_single k]
  · exact indicator_of_mem hs _
  · intro j _ hj
    apply indicator_of_notMem
    intro hjs
    rcases lt_or_gt_of_ne hj with hjk | hkj
    · have hh := ha (Nat.succ_le_of_lt hjk)
      linarith only [hjs.2, hs.1, hh]
    · have hh := ha (Nat.succ_le_of_lt hkj)
      linarith only [hs.2, hjs.1, hh]
  · intro hn
    exact (hn (Finset.mem_range.mpr hk)).elim

/-- The unreflected reference is explicitly the source's partitioned
convolution, rather than a stochastic mean. -/
theorem cellProfile_solution {H ν start : ℝ} (hν : 0 < ν) (cut : ℕ → ℝ)
    (K : ℕ) (ha : Monotone cut) (ha0 : cut 0 = 0) (haK : cut K = H)
    (v : ℕ → ℝ) {t : ℝ} (ht : t ∈ Icc 0 H) :
    expConv ν start (cellProfile cut v K) t = piecewiseComparison ν start cut v K t := by
  have h := piecewiseComparison_error (x0 := start) (xb0 := start) (d0 := 0)
    hν ht cut K ha ha0 haK v (fun _ ↦ 0)
    (cellProfile_integrable cut v K H) (by simp) (by
      intro k hk s hs
      simp only [cellProfile_cell cut ha v hk hs, sub_self, abs_zero, le_refl])
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Projection into the declared range, including either absent face. -/
def rangeProject : Option ℝ → Option ℝ → ℝ → ℝ
  | none, none, x => x
  | some a, none, x => max a x
  | none, some b, x => min b x
  | some a, some b, x => project a b x

theorem rangeProject_error (lo hi : Option ℝ) (x r : ℝ)
    (hl : ∀ a, lo = some a → a ≤ x) (hu : ∀ b, hi = some b → x ≤ b) :
    |x - rangeProject lo hi r| ≤ |x - r| := by
  have hmax (a r : ℝ) (hax : a ≤ x) : |x - max a r| ≤ |x - r| := by
    simpa only [max_comm a, max_eq_left hax] using abs_max_sub_max_le_abs x r a
  have hmin (b r : ℝ) (hxb : x ≤ b) : |x - min b r| ≤ |x - r| := by
    rcases le_total r b with hr | hr
    · simp only [min_eq_right hr, le_refl]
    · rw [min_eq_left hr, abs_of_nonpos (sub_nonpos.mpr hxb),
        abs_of_nonpos (sub_nonpos.mpr (hxb.trans hr))]
      linarith only [hr]
  rcases lo with _ | a <;> rcases hi with _ | b
  · exact le_rfl
  · exact hmin b r (hu b rfl)
  · exact hmax a r (hl a rfl)
  · exact (hmax a (min b r) (hl a rfl)).trans (hmin b r (hu b rfl))

end
end MindFormal.CalibrationTransfer
