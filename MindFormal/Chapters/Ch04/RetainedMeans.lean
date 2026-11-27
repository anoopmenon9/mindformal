import MindFormal.Chapters.Ch04.LeadGrowth
import MindFormal.Equations.ReportIllustrations
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.32 C11: arithmetic mean of a finite retained group. The harmless
totalization at the empty set is never included in the conditional experiment. -/
def retainedAverage {I : Type*} (selected : Finset I) (time : I → ℝ) : ℝ :=
  (∑ q ∈ selected, time q)/(selected.card : ℝ)

/-- 04.32 C8--C11: every nonempty subset of times in [L,U] has its
mean in that interval. Thus arbitrary within-condition deletion, including
the declared three-SD rule, preserves a certified whole-group separation. -/
theorem retainedAverage_window {I : Type*} (selected : Finset I) (time : I → ℝ)
    (hne : selected.Nonempty) {L U : ℝ} (hw : ∀ q ∈ selected, time q ∈ Icc L U) :
    retainedAverage selected time ∈ Icc L U := by
  have hc : 0 < (selected.card : ℝ) := by exact_mod_cast selected.card_pos.mpr hne
  have hl := Finset.sum_le_sum (fun q hq ↦ (hw q hq).1)
  have hu := Finset.sum_le_sum (fun q hq ↦ (hw q hq).2)
  simp only [Finset.sum_const, nsmul_eq_mul] at hl hu
  exact ⟨(le_div_iff₀ hc).mpr (by simpa [mul_comm] using hl),
    (div_le_iff₀ hc).mpr (by simpa [mul_comm] using hu)⟩

/-- 04.32 C8--C11: a condition's actual correct-response trial slots,
array onsets, retained-after-exclusion subset and common response bounds.
The selection is the declared experimental rule, not a zero-filled mean. -/
structure RetainedTrials (C : LearningRun Ω N n T Λ J 𝒩) (m : ℕ) where
  slot : Fin m → ℕ
  correct : Fin m → Fin N
  onset : Fin m → ℝ
  selected : Ω → Finset (Fin m)
  lower : ℝ
  upper : ℝ

/-- 04.32 C11: prompt-relative actual finite native time in each retained trial. -/
def RetainedTrials.time {C : LearningRun Ω N n T Λ J 𝒩} {m : ℕ}
    (R : RetainedTrials C m) (z : Ω) (q : Fin m) : ℝ :=
  (C.record (R.slot q) z).1-R.onset q

/-- 04.32 C11: measured retained group mean, used only on nonempty groups. -/
def RetainedTrials.mean {C : LearningRun Ω N n T Λ J 𝒩} {m : ℕ}
    (R : RetainedTrials C m) (z : Ω) : ℝ := retainedAverage (R.selected z) (R.time z)

/-- 04.32 C1--C9: the exact source-to-native gap is reward acquisition,
full-pool first IV capture, pulse coverage and correct V score windows in
every continuing trial. Reference margins, actual release bounds and
nonempty retained groups are the explicit intermediate obligations. -/
def RetainedTrials.Calibration {C : LearningRun Ω N n T Λ J 𝒩} {m : ℕ}
    (R : RetainedTrials C m) : Prop :=
  ∀ z ∈ C.good, (R.selected z).Nonempty ∧ ∀ q,
    ∃ w : LearningWindowMargins C z (R.correct q) (R.onset q+R.lower) (R.onset q+R.upper),
      w.phase ≤ (C.schedule z).release (R.slot q) ∧
        (C.schedule z).release (R.slot q) ≤ R.onset q+R.upper

/-- 04.32 C8--C11: source trial calibration yields the actual retained
mean interval on the constructed event. The proof first obtains every native
correct report/time, then applies the subset-average bound after exclusions. -/
theorem retained_native_window (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ}
    (R : RetainedTrials C m) (hR : R.Calibration) :
    ∀ z ∈ C.good, R.mean z ∈ Icc R.lower R.upper := by
  intro z hz
  apply retainedAverage_window _ _ (hR z hz).1
  intro q _
  obtain ⟨w,hw⟩ := (hR z hz).2 q
  have ht := (learningRun_window_at C z hz (R.slot q) (R.correct q) w hw).2
  change R.lower ≤ (C.record (R.slot q) z).1-R.onset q ∧
    (C.record (R.slot q) z).1-R.onset q ≤ R.upper
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

/-- 04.32 C9--C11 finite clause: both retained groups are nonempty
and their actual means differ by at least RHminus-RNplus with probability
>=1-epsilon. rewardCaptureRetainedCalibration names the missing complete
training/first-focus/response margin and selection-nonemptiness proof. -/
theorem live_04_32 (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (high : RetainedTrials C m) (neutral : RetainedTrials C r)
    (rewardCaptureRetainedCalibration : high.Calibration ∧ neutral.Calibration) :
    1-C.control.failure ≤ C.data.μ.real {z |
      (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty ∧
      high.lower-neutral.upper ≤ high.mean z-neutral.mean z} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  refine ⟨(rewardCaptureRetainedCalibration.1 z hz).1,
    (rewardCaptureRetainedCalibration.2 z hz).1,?_⟩
  have hh := (retained_native_window C high rewardCaptureRetainedCalibration.1 z hz).1
  have hn := (retained_native_window C neutral rewardCaptureRetainedCalibration.2 z hz).2
  linarith

/-- 04.32 C10--C11 separate mean clause: conditional on BOTH retained
groups being nonempty, their integrable bounded actual means have the source
lower gap d(1-epsilon)-H epsilon. retainedCorrectProtocol requires every
retained time to be a valid [0,H] experimental RT; empty groups are excluded.
The good event's conditional failure is derived, not assumed to equal its
unconditional failure. UI is explicit and no uncensored latency mean is asserted. -/
theorem live_04_32_mean (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (high : RetainedTrials C m) (neutral : RetainedTrials C r) {H : ℝ} (hH : 0 ≤ H)
    (rewardCaptureRetainedCalibration : high.Calibration ∧ neutral.Calibration)
    (retainedCorrectProtocol : ∀ z,
      (∀ q ∈ high.selected z, high.time z q ∈ Icc 0 H) ∧
      (∀ q ∈ neutral.selected z, neutral.time z q ∈ Icc 0 H))
    (sourceGap : 0 ≤ high.lower-neutral.upper)
    (hQ : MeasurableSet {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty})
    (positive : 0 < C.data.μ.real
      {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty})
    (actualUI : Integrable (fun z ↦ high.mean z-neutral.mean z)
      (cond C.data.μ {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty})) :
    (high.lower-neutral.upper)*(1-C.control.failure)-H*C.control.failure ≤
      ∫ z, high.mean z-neutral.mean z ∂
        (cond C.data.μ {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty}) := by
  let Q : Set Ω := {z | (high.selected z).Nonempty ∧ (neutral.selected z).Nonempty}
  have hne : C.data.μ Q ≠ 0 := by
    intro he
    have : C.data.μ.real Q = 0 := by simp [Measure.real,he]
    change 0 < C.data.μ.real Q at positive
    linarith
  let := cond_isProbabilityMeasure (μ := C.data.μ) hne
  have hsub : C.good ⊆ Q := fun z hz ↦
    ⟨(rewardCaptureRetainedCalibration.1 z hz).1,
      (rewardCaptureRetainedCalibration.2 z hz).1⟩
  have hf := live_cond_failure_of_good_subset C.data.μ Q C.good hQ
    (learningRun_good_spec C).1 positive hsub (learningRun_good_spec C).2.2
  apply bounded_read_gap (cond C.data.μ Q) C.good (learningRun_good_spec C).1 _ actualUI
    sourceGap hH hf
  · intro z hz
    have hh := (retained_native_window C high rewardCaptureRetainedCalibration.1 z hz).1
    have hn := (retained_native_window C neutral rewardCaptureRetainedCalibration.2 z hz).2
    linarith
  · intro z _
    have bounds {a : ℕ} (R : RetainedTrials C a)
        (h : ∀ q ∈ R.selected z, R.time z q ∈ Icc 0 H) : R.mean z ∈ Icc 0 H := by
      by_cases hn : (R.selected z).Nonempty
      · exact retainedAverage_window _ _ hn h
      · have he : R.selected z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        simp [RetainedTrials.mean,retainedAverage,he,hH]
    have hh := bounds high (retainedCorrectProtocol z).1
    have hn := bounds neutral (retainedCorrectProtocol z).2
    linarith [hh.1,hn.2]

end
end MindFormal
