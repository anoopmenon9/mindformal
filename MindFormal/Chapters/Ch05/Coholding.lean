import MindFormal.Chapters.Ch05.ConsistentReports
import MindFormal.Chapters.Ch02.PressAndFanCases
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.25 (5): the continuing reference's full-row lower envelope
and complete cutoff bound imply an actual link crossing after the charged
logarithmic clock. fullRowCoefficientCutoffCalibration is the missing
full-II coefficient/weighted-innovation derivation of that reference envelope;
cutoff is the declared complete (JL/R-U)/Y read, with its state-error
allowance already charged in c. E is separately charged to the link.
This proves a sufficient clock, not a first-crossing equality or recall gain. -/
theorem live_05_25 (C : LearningRun Ω N n T Λ J 𝒩)
    (link : CoordinateIndex (Fin N) n T Λ) {rate K c noise t : ℝ}
    (hr : 0 < rate) (needPositive : 0 < c+noise+C.control.error)
    (reachable : c+noise+C.control.error < K)
    (clock : passageTime rate K 0 (c+noise+C.control.error) < t)
    (ht : t ∈ Icc 0 (C.horizon : ℝ))
    (fullRowCoefficientCutoffCalibration : ∀ z ∈ C.good,
      K*(1-Real.exp (-rate*t))-noise ≤ C.refCoordinate z link t) :
    1-C.control.failure ≤ C.data.μ.real {z | c < C.coordinate z link t} := by
  have hc := (referenceActivity_strictMono hr (needPositive.trans reachable)) clock
  rw [referenceActivity_at_passage hr needPositive reachable] at hc
  have hf : c+noise+C.control.error < K*(1-Real.exp (-rate*t)) := by
    dsimp [referenceActivity] at hc
    linarith
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hd := (abs_le.mp (learningRun_coordinate_distance C z hz link t ht)).1
  have hl := fullRowCoefficientCutoffCalibration z hz
  change c < C.coordinate z link t
  linarith

/-- 05.25 complete noisy existence clause, conditional on its exact
missing construction: uniformTaylorNativeConstruction must exhibit the two
verified continuing reference paths from zero incoming rows, with early
activity cost and later benefit exceeding the sum of computed errors.
Here its endpoint inequalities are supplied, not its claimed existence.
On product draws the ACTUAL two experiments have both signs with failure
at most epsilonJoint+epsilonSingle; no noise coupling is required for this bound. -/
theorem live_05_25_reversal (joint single : LearningRun Ω N n T Λ J 𝒩) (i : Fin N)
    {early late : ℝ} (heJ : early ∈ Icc 0 (joint.horizon : ℝ))
    (hlJ : late ∈ Icc 0 (joint.horizon : ℝ))
    (heS : early ∈ Icc 0 (single.horizon : ℝ))
    (hlS : late ∈ Icc 0 (single.horizon : ℝ))
    (uniformTaylorNativeConstruction : ∀ z w,
      joint.refCoordinate z (.inr (.inl i)) early+joint.control.error+single.control.error <
        single.refCoordinate w (.inr (.inl i)) early ∧
      single.refCoordinate w (.inr (.inl i)) late+joint.control.error+single.control.error <
        joint.refCoordinate z (.inr (.inl i)) late) :
    1-joint.control.failure-single.control.failure ≤ (joint.data.μ.prod single.data.μ).real
      {z | joint.coordinate z.1 (.inr (.inl i)) early <
          single.coordinate z.2 (.inr (.inl i)) early ∧
        single.coordinate z.2 (.inr (.inl i)) late <
          joint.coordinate z.1 (.inr (.inl i)) late} := by
  have hp := live_product_good joint.data.μ single.data.μ joint.good single.good
    (learningRun_good_spec joint).1 (learningRun_good_spec single).1
    (learningRun_good_spec joint).2.2 (learningRun_good_spec single).2.2
  have hc : 1-joint.control.failure-single.control.failure =
      1-(joint.control.failure+single.control.failure) := by ring
  rw [hc]
  refine hp.trans (measureReal_mono ?_)
  intro z hz
  have a := (abs_le.mp (learningRun_coordinate_distance joint z.1 hz.1 (.inr (.inl i)) early heJ)).2
  have b :=
    (abs_le.mp (learningRun_coordinate_distance single z.2 hz.2 (.inr (.inl i)) early heS)).1
  have c := (abs_le.mp (learningRun_coordinate_distance joint z.1 hz.1 (.inr (.inl i)) late hlJ)).1
  have d := (abs_le.mp (learningRun_coordinate_distance single z.2 hz.2 (.inr (.inl i)) late hlS)).2
  have h := uniformTaylorNativeConstruction z.1 z.2
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

end
end MindFormal
