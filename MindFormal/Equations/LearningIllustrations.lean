import MindFormal.Equations.Variation
import MindFormal.Equations.Writing
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 02.19 F2, 03.15 S1: adding positive transformed load anywhere else in
the complete pool lowers a matched positive probe's active target by exactly
the displayed fraction. Subthreshold associates still contribute to this pool.
At a clipped target the strict latency consequence requires its own headroom. -/
theorem extra_pool_cost {J P extra g : ℝ} (hJ : 0 < J) (hP : 0 < P) (he : 0 < extra) :
    (J / P - g) - (J / (P + extra) - g) = J * extra / (P * (P + extra)) ∧
    J / (P + extra) - g < J / P - g := by
  have hd : 0 < P + extra := by linarith
  have hid : (J / P - g) - (J / (P + extra) - g) = J * extra / (P * (P + extra)) := by
    field_simp
    ring
  refine ⟨hid, ?_⟩
  have hp : 0 < J * extra / (P * (P + extra)) := by positivity
  linarith

/-- 02.19 F4, 03.15 S2, 04.21: with a shared start and requirement, increasing
a reachable constant target strictly shortens its reference crossing time.
Native release can mask this difference and unbounded noisy means need tails. -/
theorem target_latency_strict {ν small large start need : ℝ} (hν : 0 < ν)
    (hs : start < need) (hn : need < small) (ht : small < large) :
    passageTime ν large start need < passageTime ν small start need := by
  have h1 : 0 < large - need := by linarith
  have h2 : 0 < small - need := by linarith
  dsimp [passageTime]
  apply (div_lt_div_iff_of_pos_right hν).mpr
  apply Real.log_lt_log (div_pos (by linarith) h1)
  apply (div_lt_div_iff₀ h1 h2).mpr
  nlinarith

/-- 02.19 F4: an ordered pair of reference crossing times yields a strict
native released-time difference exactly when the common release precedes the
later crossing. This captures the pause-masking boundary without adding a clock. -/
theorem release_masks_delay {early late release : ℝ} (h : early < late) :
    max release early < max release late ↔ release < late := by
  constructor
  · intro hh
    by_contra hn
    have hl : late ≤ release := le_of_not_gt hn
    rw [max_eq_left hl, max_eq_left (h.le.trans hl)] at hh
    exact (lt_irrefl _) hh
  · intro hr
    rw [max_eq_right hr.le]
    exact max_lt hr h

/-- 03.15 S3: strict item delays sum to a strict sheet delay on any nonempty
finite sheet with matched acquisition intervals. This concerns the reference
sum, not the error-penalized uncensored noisy stopwatch distribution. -/
theorem sheet_delay_pos {I : Type*} (items : Finset I) (hne : items.Nonempty)
    (word patch : I → ℝ) (h : ∀ i ∈ items, patch i < word i) :
    0 < ∑ i ∈ items, (word i - patch i) := by
  exact Finset.sum_pos (fun i hi ↦ sub_pos.mpr (h i hi)) hne

/-- 04.20 R2-R3: charging practice loss, baseline movement and both retention
budgets yields a strict test-time link separation. Actual recall still needs
the two links to straddle the native report boundary, not just differ. -/
theorem retained_practice_loss
    {initial loss delayPractice baselineLoss delayBase practiced base : ℝ}
    (hp : practiced ≤ initial - loss + delayPractice)
    (hb : initial - baselineLoss - delayBase ≤ base)
    (hm : delayPractice + baselineLoss + delayBase < loss) : practiced < base := by
  linarith

/-- 04.22 T3: in the matched-coefficient reference special case, finite
feedback scales an initially positive relation gap by a positive exponential
and cannot reset it to zero. Contraction additionally needs nonnegative loss.
General feedback retains the preceding mismatch and needs its error budgets. -/
theorem feedback_gap_persists {H : ℝ} (hH : 0 ≤ H) (gap loss accumulated : ℝ → ℝ)
    (hg : ∀ t ∈ Set.Icc 0 H, HasDerivAt gap (-loss t * gap t) t)
    (ha : ∀ t ∈ Set.Icc 0 H, HasDerivAt accumulated (loss t) t)
    (ha0 : accumulated 0 = 0) (hg0 : 0 < gap 0) : 0 < gap H := by
  have hv := writer_variation hH gap (fun _ ↦ 0) loss accumulated
    (fun t ht ↦ by simpa using hg t ht) ha ha0 (by simp)
  rw [hv]
  simpa using mul_pos (Real.exp_pos (-accumulated H)) hg0

/-- 04.21 S3: count of periodic reference reports, including the first at its
attained latency. A first report beyond H gives zero; the endpoint is included.
Completed thought endings, actual native cycles and pulse separation are separate. -/
def periodicReportCount (first period H : ℝ) : ℕ :=
  if first ≤ H then Nat.floor ((H - first) / period) + 1 else 0

/-- 04.21 S3: the floor count includes exactly those periodic reference
report indices whose time is at most the horizon, with equality included.
This proves the integer boundary rather than inferring a new report solely
from a shorter crossing time. -/
theorem periodic_report_membership {first period H : ℝ} (hp : 0 < period) (n : ℕ) :
    n < periodicReportCount first period H ↔ first + (n : ℝ) * period ≤ H := by
  by_cases h : first ≤ H
  · simp only [periodicReportCount, ite_eq_left h, Nat.lt_succ_iff]
    rw [Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr h) hp.le), le_div_iff₀ hp]
    constructor <;> intro hh <;> linarith
  · simp only [periodicReportCount, ite_eq_right h, Nat.not_lt_zero, false_iff]
    have hn : 0 ≤ (n : ℝ) * period := mul_nonneg (Nat.cast_nonneg _) hp.le
    linarith

end
end MindFormal
