import MindFormal.Run.LearningCoordinates
import MindFormal.Chapters.Ch04.Reports
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 04.24 P4--P5a: both activity and learned-link leads grow on the
constructed run with probability >=1-epsilon. The named
fullCoefficientGrowthCalibration is the missing P1--P3 full-state derivative,
matrix-allowance and rival-budget identification with the verified learning
reference. The two resulting P5a lower margins gx,gw must exceed 4E.
This proves net endpoint growth, not Brownian path monotonicity. -/
theorem live_04_24 (C : LearningRun Ω N n T Λ J 𝒩)
    (x rivalX w rivalW : CoordinateIndex (Fin N) n T Λ) {s t gx gw : ℝ}
    (hs : s ∈ Icc 0 (C.horizon : ℝ)) (ht : t ∈ Icc 0 (C.horizon : ℝ))
    (fullCoefficientGrowthCalibration : ∀ z ∈ C.good,
      gx ≤ (C.refCoordinate z x t-C.refCoordinate z rivalX t)-
        (C.refCoordinate z x s-C.refCoordinate z rivalX s) ∧
      gw ≤ (C.refCoordinate z w t-C.refCoordinate z rivalW t)-
        (C.refCoordinate z w s-C.refCoordinate z rivalW s))
    (activityMargin : 4*C.control.error < gx) (linkMargin : 4*C.control.error < gw) :
    1-C.control.failure ≤ C.data.μ.real {z |
      C.coordinate z x s-C.coordinate z rivalX s < C.coordinate z x t-C.coordinate z rivalX t ∧
      C.coordinate z w s-C.coordinate z rivalW s < C.coordinate z w t-C.coordinate z rivalW t} := by
  have hx := learningRun_lead_growth C x rivalX hs ht
    (fun z hz ↦ activityMargin.trans_le (fullCoefficientGrowthCalibration z hz).1)
  have hw := learningRun_lead_growth C w rivalW hs ht
    (fun z hz ↦ linkMargin.trans_le (fullCoefficientGrowthCalibration z hz).2)
  exact (learningRun_good_spec C).2.1.trans (measureReal_mono (fun z hz ↦ ⟨hx z hz,hw z hz⟩))

/-- 04.26 R2--R6: the exposure clock is derived, then all future native
returns of i are excluded and its pulse expires within rho, through H.
wearExposureScoreCalibration names the missing full-III one-thought scalar
identification and transformed innovation/value budget that imply the
reference attention bound once exposure exceeds Q. gamma>EY is explicit.
This is finite-horizon cessation, with neither a perpetual claim nor a mean. -/
theorem live_04_26 (C : LearningRun Ω N n T Λ J 𝒩)
    (hY : LocallyLipschitz C.data.reads.attention) (i : Fin N) {rate p0 Q gamma : ℝ}
    (hr : 0 < rate) (hQ : 0 < Q) (hreach : Q < p0^2/(2*rate))
    (margin : C.control.scoreError _ hY < gamma)
    (wearExposureScoreCalibration : ∀ z ∈ C.good, ∀ t ∈ Icc 0 (C.horizon : ℝ),
      Q ≤ p0^2/(2*rate)*(1-Real.exp (-(2*rate)*t)) →
        C.refAttention z i t ≤ C.data.reads.attentionBar-gamma) :
    let finish := passageTime (2*rate) (p0^2/(2*rate)) 0 Q
    1-C.control.failure ≤ C.data.μ.real {z |
      (∀ k t, finish ≤ t → ((C.focus z).search k).event ≠ some (t,i)) ∧
      (∀ t ∈ Icc 0 (C.horizon : ℝ), finish+C.data.pause true ≤ t →
        (C.data.toPhysicalNoiseData.globalData z).pulse t i = 0)} := by
  dsimp only
  have hf : 0 ≤ passageTime (2*rate) (p0^2/(2*rate)) 0 Q := by
    by_contra hn
    have hle := (exposure_clock hr hQ hreach (t := 0)).mpr (le_of_lt (lt_of_not_ge hn))
    simp at hle
    linarith
  have hend : ∀ z ∈ C.good,
      ∀ t ∈ Icc (passageTime (2*rate) (p0^2/(2*rate)) 0 Q) (C.horizon : ℝ),
      C.refAttention z i t < C.data.reads.attentionBar-C.control.scoreError _ hY := by
    intro z hz t ht
    have he := (exposure_clock hr hQ hreach).mpr ht.1
    have hy := wearExposureScoreCalibration z hz t ⟨hf.trans ht.1,ht.2⟩ he
    linarith
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  exact ⟨learningRun_focus_excluded C hY i hend z hz,learningRun_focus_pulse_end C hY i hend z hz⟩

/-- 04.28 B1--B7: native stop/continue accuracy reversal. The named
wrongBindingRetentionReadCalibration is the missing full-II acquisition,
retention and opposite complete-pool read-window derivation. The reference
codes identify the correct label; it need only occur once in the scored
window, and every scored slot is an actual native record. The B6/B7
protected comparison uses the same theorem with its protected calibration. -/
theorem live_04_28 (C : LearningRun Ω N n T Λ J 𝒩) {m r : ℕ}
    (stop : ReportPlan C m) (continued : ReportPlan C r) (correct : Fin N)
    (wrongBindingRetentionReadCalibration : stop.Margins ∧ continued.Margins)
    (referenceReversal : ∀ z, reported (stop.label z) correct ∧
      ¬reported (continued.label z) correct) :
    1-2*C.control.failure ≤ C.data.μ.real {z | reported (stop.observed z) correct}-
      C.data.μ.real {z | reported (continued.observed z) correct} := by
  exact live_04_20 C stop continued correct wrongBindingRetentionReadCalibration referenceReversal

end
end MindFormal
