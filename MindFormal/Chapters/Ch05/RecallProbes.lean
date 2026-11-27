import MindFormal.Chapters.Ch05.HoldingReports
import MindFormal.Equations.HoldingIllustrations
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- 05.17 (17.2)--(17.5): the probability of an actual native word
report is within epsilon of b+(1-b)F for the source serial-decay availability
F. countingWordRecallCalibration is the missing complete zero-target,
no-refresh and durable/transient native report-margin proof.
durableTransientReference identifies the reference route union, and
durableLaw supplies its preparation marginal. No inter-word independence,
activity clamp, reset or empirical guess distribution is manufactured. -/
theorem live_05_17 (C : LearningRun Ω N n T Λ J 𝒩) {m : ℕ} (P : ReportPlan C m)
    (word : Fin N) (durable : Set Ω) (b ν target encoding wait need : ℝ)
    (countingWordRecallCalibration : P.Margins)
    (durableLaw : C.data.μ.real durable = b)
    (durableTransientReference : ∀ z, reported (P.label z) word ↔ z ∈ durable ∨
      need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*wait)) :
    |C.data.μ.real {z | reported (P.observed z) word}-
      (b+(1-b)*(if need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*wait)
        then 1 else 0))| ≤ C.control.failure := by
  have he : {z | reported (P.label z) word} = durable ∪
      {_z : Ω | need ≤ target*(1-Real.exp (-ν*encoding))*Real.exp (-ν*wait)} := by
    ext z; exact durableTransientReference z
  have h := reportPlan_event_probability C P countingWordRecallCalibration
    (fun _ v ↦ reported v word)
  rw [he,durable_recall_distribution,durableLaw] at h
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- 05.18 (18.1)--(18.7): the actual native balanced-probe accuracy
is within epsilon of one half plus the available tested fraction divided by
two. stableOverlapProbeCalibration is the missing admissible-root/active-
branch contraction, settling, complete learning and native probe-margin
derivation. balancedProbeReferenceLaw supplies the uniform/default-matching
preparation identification; full-pool numerators, gates and need remain explicit. -/
theorem live_05_18 (C : LearningRun Ω N n T Λ J 𝒩) (P : ReportPlan C 1)
    (answer : Ω → Fin N) (tested : Finset (Fin N)) (input need : Fin N → ℝ) (pool gate : ℝ)
    (stableOverlapProbeCalibration : P.Margins)
    (balancedProbeReferenceLaw : C.data.μ.real {z | P.label z 0 = .inl (answer z)} =
      1/2+((tested.filter (fun i ↦ need i ≤ input i/pool-gate)).card : ℝ)/(2*tested.card)) :
    |C.data.μ.real {z | P.observed z 0 = .inl (answer z)}-
      (1/2+((tested.filter (fun i ↦ need i ≤ input i/pool-gate)).card : ℝ)/
        (2*tested.card))| ≤ C.control.failure := by
  have h := reportPlan_event_probability C P stableOverlapProbeCalibration
    (fun z v ↦ v 0 = .inl (answer z))
  rw [balancedProbeReferenceLaw] at h
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

/-- 05.21 (21.2)--(21.3): the exact matched-coefficient high/low gain
reference difference transfers to the two learned coordinates of an actual
run, after both complete-episode/retention errors and 2E. The named
gainEpisodeAndRetentionCalibration is the missing full signed-II coefficient,
primitive-integral and tail identification; gain alone does not certify it. -/
theorem live_05_21 (C : LearningRun Ω N n T Λ J 𝒩)
    (high low : CoordinateIndex (Fin N) n T Λ) {t initial equilibrium mH mL rate duration eH eL : ℝ}
    (ht : t ∈ Icc 0 (C.horizon : ℝ))
    (gainEpisodeAndRetentionCalibration : ∀ z ∈ C.good,
      (equilibrium-initial)*(Real.exp (-mL*rate*duration)-Real.exp (-mH*rate*duration))-eH-eL ≤
        C.refCoordinate z high t-C.refCoordinate z low t) :
    1-C.control.failure ≤ C.data.μ.real {z |
      (equilibrium-initial)*(Real.exp (-mL*rate*duration)-Real.exp (-mH*rate*duration))-
        eH-eL-2*C.control.error ≤ C.coordinate z high t-C.coordinate z low t} := by
  refine (learningRun_good_spec C).2.1.trans (measureReal_mono ?_)
  intro z hz
  have hh := (abs_le.mp (learningRun_coordinate_distance C z hz high t ht)).1
  have hl := (abs_le.mp (learningRun_coordinate_distance C z hz low t ht)).2
  have hr := gainEpisodeAndRetentionCalibration z hz
  change _ ≤ C.coordinate z high t-C.coordinate z low t
  linarith

end
end MindFormal
