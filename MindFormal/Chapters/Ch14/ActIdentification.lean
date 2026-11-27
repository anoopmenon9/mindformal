import MindFormal.Chapters.Ch14.ReadRecalibration
import MindFormal.Equations.NativeCompletion
set_option linter.style.header false

namespace MindFormal.ActIdentification
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- Positive affine read changes preserve the native law, by the existing
admitted read transport; its regularity obligations are all discharged. -/
theorem affine_law (E : StateExperiment Ω N n T Λ J)
    (a b : ℝ) (ha : 0 < a) :
    RevealedChoice.completeRecordLaw
      (ReadRecalibration.affineExperiment E a b 1 0 ha zero_lt_one) =
      RevealedChoice.completeRecordLaw E :=
  ReadRecalibration.complete_record_law E _ _ _ _ _ _ _ _ _ _

/-- Within any calibrated class containing an admitted positive-bar
candidate and its allowed common read/bar rescaling, the full native act
record does not recover the bar. No equality of observation laws is assumed. -/
theorem bar_not_identified (E : StateExperiment Ω N n T Λ J)
    (C : Set (StateExperiment Ω N n T Λ J)) (he : E ∈ C)
    (hbar : E.mind.reads.actionBar ≠ 0)
    (closed : ∀ F ∈ C, ReadRecalibration.affineExperiment F 2 0 1 0
      (by norm_num) zero_lt_one ∈ C) :
    ∃ F ∈ C, RevealedChoice.completeRecordLaw F =
      RevealedChoice.completeRecordLaw E ∧ F.mind.reads.actionBar ≠ E.mind.reads.actionBar := by
  refine ⟨_, closed E he, affine_law E 2 0 (by norm_num), ?_⟩
  change 2 * E.mind.reads.actionBar + 0 ≠ E.mind.reads.actionBar
  intro h
  exact hbar (by linarith)

/-- The same admitted common scaling leaves every native mark law fixed
and changes any selected nonzero output magnitude. Calibration and the
selected quantity are the only restrictions on the candidate class. -/
theorem magnitude_not_identified (E : StateExperiment Ω N n T Λ J)
    (C : Set (StateExperiment Ω N n T Λ J)) (he : E ∈ C)
    (z : NativeReadState n T) (hz : E.mind.reads.output z ≠ 0)
    (closed : ∀ F ∈ C, ReadRecalibration.affineExperiment F 2 0 1 0
      (by norm_num) zero_lt_one ∈ C) :
    ∃ F ∈ C, RevealedChoice.completeRecordLaw F =
      RevealedChoice.completeRecordLaw E ∧ F.mind.reads.output z ≠ E.mind.reads.output z := by
  refine ⟨_, closed E he, affine_law E 2 0 (by norm_num), ?_⟩
  change 2 * E.mind.reads.output z + 0 ≠ E.mind.reads.output z
  intro h
  exact hz (by linarith)

/-- Known initial/release hits imply qualification, allowing any overshoot.
This statement makes no equality claim about the selected maximum. -/
theorem release_qualification {M : ℕ} {score : ℝ → Fin M → ℝ}
    {bar release H : ℝ}
    (S : NativeSearch (fun s j ↦ score s j - bar) score release H)
    (i : Fin M) (he : S.event = some (release, i)) :
    bar ≤ score release i ∧ ∀ j, score release j ≤ score release i := by
  have hi := (S.attained release i he).2.2
  refine ⟨by linarith, ?_⟩
  intro j
  by_cases hj : bar ≤ score release j
  · exact S.maximal release i he j (by linarith)
  · linarith

/-- The release inequalities allow arbitrary strict overshoot: applying
the same native rule to a constant path above the bar yields its release
hit. Thus equality is not inferred at an initial or refractory release. -/
theorem release_qualification_and_overshoot {M : ℕ} {score : ℝ → Fin M → ℝ}
    {bar release H : ℝ}
    (S : NativeSearch (fun s j ↦ score s j - bar) score release H)
    (i : Fin M) (he : S.event = some (release, i)) :
    bar ≤ score release i ∧ (∀ j, score release j ≤ score release i) ∧
    ∀ value : ℝ, bar < value →
      ∀ S' : NativeSearch (fun _ (_ : Fin 1) ↦ value - bar)
        (fun _ _ ↦ value) release H,
        S'.event = some (release, 0) ∧ bar < value := by
  obtain ⟨hq, hm⟩ := release_qualification S i he
  refine ⟨hq, hm, fun value hv S' ↦ ?_⟩
  exact ⟨native_constant_tie hv.le (S.attained release i he).2.1 S', hv⟩
end
end MindFormal.ActIdentification
