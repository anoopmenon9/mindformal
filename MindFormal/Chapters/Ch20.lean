import MindFormal.Chapters.Ch20.OmissionTests.Paired
import MindFormal.Chapters.Ch20.CreditRouteLoss
import MindFormal.Chapters.Ch20.Payments
import MindFormal.Tools.SequentialEvents
import MindFormal.Run.ProjectedHistory
import MindFormal.Chapters.Ch20.Exercise
import MindFormal.Run.OwnLinearNoise
import MindFormal.Equations.SupportRead
import MindFormal.Chapters.Ch20.CaptureBounds
import MindFormal.Chapters.Ch20.Capture
import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Chapters.Ch20.PreparationOnset
import MindFormal.Chapters.Ch20.PreparationCost
import MindFormal.Chapters.Ch20.Continuation
import MindFormal.Run.ReadinessEvents
import MindFormal.Run.ReadinessAnswer
import MindFormal.Run.Readiness
import MindFormal.Chapters.Ch20.ReadinessOrder
import MindFormal.Chapters.Ch20.Preparation
import MindTag
import MindFormal.Chapters.Ch20.CaptureCompletion
import MindFormal.Chapters.Ch20.FlatValueReads
import MindFormal.Chapters.Ch20.ConflictingAim
import MindFormal.Chapters.Ch20.OmissionTests.L84.BuiltFamily
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Chapter 20: L33 restatements of existing proofs. Clause tags await the independent read. -/
namespace MindFormal
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12 u_13 u_14 u_15 u_16 u_17 u_18 u_19 u_20

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`. Existing source: Readiness.notice_stopping_time_own_floor. -/
@[clause "24.5" 1]
theorem result_24_5_notice_stopping_time_own_floor
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    MeasureTheory.IsStoppingTime E.ground.filtration (MindFormal.Readiness.noticeTime E Q bar clearance) :=
  @MindFormal.Readiness.notice_stopping_time_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`. Existing source: Readiness.understanding_stopping_time_own_floor_corner. -/
@[clause "24.5" 2]
theorem result_24_5_understanding_stopping_time_own_floor_corner
    {Ω : Type u_1} [_inst : MeasurableSpace Ω]
      {N n : ℕ} {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    MeasureTheory.IsStoppingTime E.ground.filtration (MindFormal.Readiness.understandingTime E Q bar clearance) :=
  @MindFormal.Readiness.understanding_stopping_time_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`. Existing source: Readiness.answer_stopping_time_own_floor. -/
@[clause "24.5" 3]
theorem result_24_5_answer_stopping_time_own_floor
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    MeasureTheory.IsStoppingTime E.ground.filtration (MindFormal.Readiness.answerTime E Q bar clearance) :=
  @MindFormal.Readiness.answer_stopping_time_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `H`, `ω`. Existing source: Readiness.notice_time_le_iff. -/
@[clause "24.5" 4]
theorem result_24_5_notice_time_le_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (H : NNReal)
      (ω : Ω) :
    MindFormal.Readiness.noticeTime E Q bar clearance ω ≤ WithTop.some H ↔
        ω ∈ MindFormal.Readiness.noticed E Q bar clearance H :=
  @MindFormal.Readiness.notice_time_le_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance H ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `H`, `ω`. Existing source: Readiness.understanding_time_le_iff. -/
@[clause "24.5" 5]
theorem result_24_5_understanding_time_le_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (H : NNReal)
      (ω : Ω) :
    MindFormal.Readiness.understandingTime E Q bar clearance ω ≤ WithTop.some H ↔
        ω ∈ MindFormal.Readiness.understood E Q bar clearance H :=
  @MindFormal.Readiness.understanding_time_le_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance H ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `H`, `ω`. Existing source: Readiness.answer_time_le_iff. -/
@[clause "24.5" 6]
theorem result_24_5_answer_time_le_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (H : NNReal)
      (ω : Ω) :
    MindFormal.Readiness.answerTime E Q bar clearance ω ≤ WithTop.some H ↔
        ω ∈ MindFormal.Readiness.answered E Q bar clearance H :=
  @MindFormal.Readiness.answer_time_le_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance H ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `ω`. Existing source: Readiness.response_times_infima. -/
@[clause "24.5" 7]
theorem result_24_5_notice_infimum
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (ω : Ω) :
    MindFormal.Readiness.noticeTime E Q bar clearance ω =
          InfSet.sInf
            ((fun (H : NNReal) => WithTop.some H) '' {H : NNReal | ω ∈ MindFormal.Readiness.noticed E Q bar clearance H}) ∧
        MindFormal.Readiness.understandingTime E Q bar clearance ω =
            InfSet.sInf
              ((fun (H : NNReal) => WithTop.some H) ''
                {H : NNReal | ω ∈ MindFormal.Readiness.understood E Q bar clearance H}) ∧
          MindFormal.Readiness.answerTime E Q bar clearance ω =
            InfSet.sInf
              ((fun (H : NNReal) => WithTop.some H) '' {H : NNReal | ω ∈ MindFormal.Readiness.answered E Q bar clearance H}) :=
  @MindFormal.Readiness.response_times_infima Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `ω`. Existing source: Readiness.response_times_infima. -/
@[clause "24.5" 8]
theorem result_24_5_understanding_infimum
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (ω : Ω) :
    MindFormal.Readiness.noticeTime E Q bar clearance ω =
          InfSet.sInf
            ((fun (H : NNReal) => WithTop.some H) '' {H : NNReal | ω ∈ MindFormal.Readiness.noticed E Q bar clearance H}) ∧
        MindFormal.Readiness.understandingTime E Q bar clearance ω =
            InfSet.sInf
              ((fun (H : NNReal) => WithTop.some H) ''
                {H : NNReal | ω ∈ MindFormal.Readiness.understood E Q bar clearance H}) ∧
          MindFormal.Readiness.answerTime E Q bar clearance ω =
            InfSet.sInf
              ((fun (H : NNReal) => WithTop.some H) '' {H : NNReal | ω ∈ MindFormal.Readiness.answered E Q bar clearance H}) :=
  @MindFormal.Readiness.response_times_infima Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `ω`. Existing source: Readiness.response_times_infima. -/
@[clause "24.5" 9]
theorem result_24_5_answer_infimum
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (ω : Ω) :
    MindFormal.Readiness.noticeTime E Q bar clearance ω =
          InfSet.sInf
            ((fun (H : NNReal) => WithTop.some H) '' {H : NNReal | ω ∈ MindFormal.Readiness.noticed E Q bar clearance H}) ∧
        MindFormal.Readiness.understandingTime E Q bar clearance ω =
            InfSet.sInf
              ((fun (H : NNReal) => WithTop.some H) ''
                {H : NNReal | ω ∈ MindFormal.Readiness.understood E Q bar clearance H}) ∧
          MindFormal.Readiness.answerTime E Q bar clearance ω =
            InfSet.sInf
              ((fun (H : NNReal) => WithTop.some H) '' {H : NNReal | ω ∈ MindFormal.Readiness.answered E Q bar clearance H}) :=
  @MindFormal.Readiness.response_times_infima Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `ω`, `t`. Existing source: Readiness.continuous_read_attained. -/
@[clause "24.5" 10]
theorem result_24_5_notice_attained
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (ω : Ω)
      (t : NNReal) :
    (MindFormal.Readiness.noticeTime E Q bar clearance ω = WithTop.some t →
          ∃ q ∈ Q, bar + clearance ≤ (E.supportHistory ω).x t.toReal q.1) ∧
        (MindFormal.Readiness.understandingTime E Q bar clearance ω = WithTop.some t →
          ∃ q ∈ Q,
            bar + clearance ≤ (E.supportHistory ω).x t.toReal q.1 ∧ bar + clearance ≤ (E.supportHistory ω).x t.toReal q.2.1) :=
  @MindFormal.Readiness.continuous_read_attained Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance ω t

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `ω`, `t`. Existing source: Readiness.continuous_read_attained. -/
@[clause "24.5" 11]
theorem result_24_5_understanding_attained
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (ω : Ω)
      (t : NNReal) :
    (MindFormal.Readiness.noticeTime E Q bar clearance ω = WithTop.some t →
          ∃ q ∈ Q, bar + clearance ≤ (E.supportHistory ω).x t.toReal q.1) ∧
        (MindFormal.Readiness.understandingTime E Q bar clearance ω = WithTop.some t →
          ∃ q ∈ Q,
            bar + clearance ≤ (E.supportHistory ω).x t.toReal q.1 ∧ bar + clearance ≤ (E.supportHistory ω).x t.toReal q.2.1) :=
  @MindFormal.Readiness.continuous_read_attained Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance ω t

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `ω`, `t`, `ht`. Existing source: Readiness.answer_time_attained. -/
@[clause "24.5" 12]
theorem result_24_5_answer_time_attained
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (ω : Ω)
      (t : NNReal) (ht : MindFormal.Readiness.answerTime E Q bar clearance ω = WithTop.some t) :
    ∃ q ∈ Q,
        bar + clearance ≤ (E.supportHistory ω).x t.toReal q.1 ∧
          bar + clearance ≤ (E.supportHistory ω).x t.toReal q.2.1 ∧
            ∃ (k : ℕ), (E.supportHistory ω).finiteEvent t Bool.false k = Option.some (t.toReal, q.2.2) :=
  @MindFormal.Readiness.answer_time_attained Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance ω t ht

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `ω`. Existing source: Readiness.response_times_nested. -/
@[clause "24.5" 13]
theorem result_24_5_notice_before_understanding
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (ω : Ω) :
    MindFormal.Readiness.noticeTime E Q bar clearance ω ≤ MindFormal.Readiness.understandingTime E Q bar clearance ω ∧
        MindFormal.Readiness.understandingTime E Q bar clearance ω ≤ MindFormal.Readiness.answerTime E Q bar clearance ω :=
  @MindFormal.Readiness.response_times_nested Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `ω`. Existing source: Readiness.response_times_nested. -/
@[clause "24.5" 14]
theorem result_24_5_understanding_before_answer
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (ω : Ω) :
    MindFormal.Readiness.noticeTime E Q bar clearance ω ≤ MindFormal.Readiness.understandingTime E Q bar clearance ω ∧
        MindFormal.Readiness.understandingTime E Q bar clearance ω ≤ MindFormal.Readiness.answerTime E Q bar clearance ω :=
  @MindFormal.Readiness.response_times_nested Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`,
`bar`, `clearance`, `H`, `ω`. Existing source: Readiness.answered_iff. -/
@[clause "24.5" 15]
theorem result_24_5_answered_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (H : NNReal)
      (ω : Ω) :
    ω ∈ MindFormal.Readiness.answered E Q bar clearance H ↔
        ∃ t ≤ H,
          ∃ q ∈ Q,
            bar + clearance ≤ (E.supportHistory ω).x t.toReal q.1 ∧
              bar + clearance ≤ (E.supportHistory ω).x t.toReal q.2.1 ∧
                ∃ (k : ℕ), (E.supportHistory ω).finiteEvent t Bool.false k = Option.some (t.toReal, q.2.2) :=
  @MindFormal.Readiness.answered_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance H ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E is any original admitted own-noise StateExperiment, Q its fixed finite
calibrated cue/implication/native-answer triples, bar and clearance its declared read
thresholds, and the displayed times and labels its instrument. Empty instruments and the
ordinary floor are included. All gain, value, focus, action and actual returned-input evolution
remains native. E: finite-time equality is used only to read an attained finite infimum; no
extra continuity, adaptation or filtration regularity is assumed.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `bar`,
`clearance`, `H`. Existing source: Readiness.no_carriers. -/
@[clause "24.5" 18]
theorem result_24_5_empty_answer
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (bar clearance : ℝ) (H : NNReal) :
    MindFormal.Readiness.answered E ∅ bar clearance H = ∅ :=
  @MindFormal.Readiness.no_carriers Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E bar clearance H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E,control and their comparison arms are the original changed/control
StateExperiments on the common probe domain and finite fixed calibrated instrument. Profile
probabilities are within each specified experiment; no distribution over probes is introduced.
E: all confidence and false-alarm levels include zero; any displayed order/comparison hypotheses
are the chosen profile comparison itself.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`, `control`, `Q`, `bar`,
`clearance`, `d`, `H`. Existing source: Readiness.profiles_in_unit_interval. -/
@[clause "24.5" 19]
theorem result_24_5_answer_probability
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (d : D) (H : NNReal) :
    MindFormal.Readiness.responseProfile E Q bar clearance d H ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1) ∧
        MindFormal.Readiness.falseProfile control Q bar clearance d H ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1) :=
  @MindFormal.Readiness.profiles_in_unit_interval Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance d H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E,control and their comparison arms are the original changed/control
StateExperiments on the common probe domain and finite fixed calibrated instrument. Profile
probabilities are within each specified experiment; no distribution over probes is introduced.
E: all confidence and false-alarm levels include zero; any displayed order/comparison hypotheses
are the chosen profile comparison itself.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`, `control`, `Q`, `bar`,
`clearance`, `d`, `H`. Existing source: Readiness.profiles_in_unit_interval. -/
@[clause "24.5" 20]
theorem result_24_5_false_probability
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (d : D) (H : NNReal) :
    MindFormal.Readiness.responseProfile E Q bar clearance d H ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1) ∧
        MindFormal.Readiness.falseProfile control Q bar clearance d H ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1) :=
  @MindFormal.Readiness.profiles_in_unit_interval Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance d H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E,control and their comparison arms are the original changed/control
StateExperiments on the common probe domain and finite fixed calibrated instrument. Profile
probabilities are within each specified experiment; no distribution over probes is introduced.
E: all confidence and false-alarm levels include zero; any displayed order/comparison hypotheses
are the chosen profile comparison itself.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`, `control`, `Q`, `bar`,
`clearance`, `d`. Existing source: Readiness.profiles_monotone. -/
@[clause "24.5" 21]
theorem result_24_5_answer_monotone
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (d : D) :
    Monotone (MindFormal.Readiness.responseProfile E Q bar clearance d) ∧
        Monotone (MindFormal.Readiness.falseProfile control Q bar clearance d) :=
  @MindFormal.Readiness.profiles_monotone Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance d

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E,control and their comparison arms are the original changed/control
StateExperiments on the common probe domain and finite fixed calibrated instrument. Profile
probabilities are within each specified experiment; no distribution over probes is introduced.
E: all confidence and false-alarm levels include zero; any displayed order/comparison hypotheses
are the chosen profile comparison itself.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`, `control`, `Q`, `bar`,
`clearance`, `d`. Existing source: Readiness.profiles_monotone. -/
@[clause "24.5" 22]
theorem result_24_5_false_monotone
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (d : D) :
    Monotone (MindFormal.Readiness.responseProfile E Q bar clearance d) ∧
        Monotone (MindFormal.Readiness.falseProfile control Q bar clearance d) :=
  @MindFormal.Readiness.profiles_monotone Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance d

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E,control and their comparison arms are the original changed/control
StateExperiments on the common probe domain and finite fixed calibrated instrument. Profile
probabilities are within each specified experiment; no distribution over probes is introduced.
E: all confidence and false-alarm levels include zero; any displayed order/comparison hypotheses
are the chosen profile comparison itself.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`, `control`, `E'`, `control'`, `Q`,
`bar`, `clearance`. Existing source: Readiness.selective_native_profile_own_floor_corner. -/
@[clause "24.5" 23]
theorem result_24_5_selective_native_profile_own_floor_corner
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {D : Type u_5} (E control E' control' : D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    (∀ p ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1),
          ∀ η ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1),
            {q : D × NNReal |
                p ≤ MindFormal.Readiness.responseProfile E Q bar clearance q.1 q.2 ∧
                  MindFormal.Readiness.falseProfile control Q bar clearance q.1 q.2 ≤ η} ⊆
              {q : D × NNReal |
                p ≤ MindFormal.Readiness.responseProfile E' Q bar clearance q.1 q.2 ∧
                  MindFormal.Readiness.falseProfile control' Q bar clearance q.1 q.2 ≤ η}) ↔
        ∀ (q : D × NNReal),
          MindFormal.Readiness.responseProfile E Q bar clearance q.1 q.2 ≤
              MindFormal.Readiness.responseProfile E' Q bar clearance q.1 q.2 ∧
            MindFormal.Readiness.falseProfile control' Q bar clearance q.1 q.2 ≤
              MindFormal.Readiness.falseProfile control Q bar clearance q.1 q.2 :=
  @MindFormal.Readiness.selective_native_profile_own_floor_corner Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control E' control' Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E,control and their comparison arms are the original changed/control
StateExperiments on the common probe domain and finite fixed calibrated instrument. Profile
probabilities are within each specified experiment; no distribution over probes is introduced.
E: all confidence and false-alarm levels include zero; any displayed order/comparison hypotheses
are the chosen profile comparison itself.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `X`, `D`, `E`, `control`, `Q`, `bar`,
`clearance`. Existing source: Readiness.native_profile_preorder. -/
@[clause "24.5" 24]
theorem result_24_5_profile_reflexive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseProfile (E x) Q bar clearance q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseProfile (control x) Q bar clearance q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.native_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E,control and their comparison arms are the original changed/control
StateExperiments on the common probe domain and finite fixed calibrated instrument. Profile
probabilities are within each specified experiment; no distribution over probes is introduced.
E: all confidence and false-alarm levels include zero; any displayed order/comparison hypotheses
are the chosen profile comparison itself.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `X`, `D`, `E`, `control`, `Q`, `bar`,
`clearance`. Existing source: Readiness.native_profile_preorder. -/
@[clause "24.5" 25]
theorem result_24_5_profile_transitive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseProfile (E x) Q bar clearance q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseProfile (control x) Q bar clearance q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.native_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.5; ORDER L33. P: E,control and their comparison arms are the original changed/control
StateExperiments on the common probe domain and finite fixed calibrated instrument. Profile
probabilities are within each specified experiment; no distribution over probes is introduced.
E: all confidence and false-alarm levels include zero; any displayed order/comparison hypotheses
are the chosen profile comparison itself.  Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `X`, `D`, `E`, `control`, `Q`, `bar`,
`clearance`. Existing source: Readiness.native_profile_preorder. -/
@[clause "24.5" 26]
theorem result_24_5_profile_antisymmetry
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseProfile (E x) Q bar clearance q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseProfile (control x) Q bar clearance q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.native_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`,
`τ`, `hτ`. Existing source: Readiness.answerFrom_stopping_time_own_floor. -/
@[clause "24.10" 1]
theorem result_24_10_answerFrom_stopping_time_own_floor
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      {τ : Ω → NNReal} (hτ : MeasureTheory.IsStoppingTime E.ground.filtration fun (ω : Ω) => WithTop.some (τ ω)) :
    MeasureTheory.IsStoppingTime E.ground.filtration (MindFormal.Readiness.answerTimeFrom E Q bar clearance τ) :=
  @MindFormal.Readiness.answerFrom_stopping_time_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ hτ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`,
`τ`, `hτ`. Existing source: Readiness.understandingFrom_stopping_time_own_floor. -/
@[clause "24.10" 2]
theorem result_24_10_understandingFrom_stopping_time_own_floor
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      {τ : Ω → NNReal} (hτ : MeasureTheory.IsStoppingTime E.ground.filtration fun (ω : Ω) => WithTop.some (τ ω)) :
    MeasureTheory.IsStoppingTime E.ground.filtration (MindFormal.Readiness.understandingTimeFrom E Q bar clearance τ) :=
  @MindFormal.Readiness.understandingFrom_stopping_time_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ hτ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`,
`τ`, `H`, `ω`. Existing source: Readiness.after_event_reads. -/
@[clause "24.10" 3]
theorem result_24_10_answer_read
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      (τ : Ω → NNReal) (H : NNReal) (ω : Ω) :
    (MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H) ↔
          ω ∈ MindFormal.Readiness.answeredFrom E Q bar clearance τ (τ ω + H)) ∧
        (MindFormal.Readiness.understandingTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H) ↔
          ω ∈ MindFormal.Readiness.understoodFrom E Q bar clearance τ (τ ω + H)) :=
  @MindFormal.Readiness.after_event_reads Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ H ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`,
`τ`, `H`, `ω`. Existing source: Readiness.after_event_reads. -/
@[clause "24.10" 4]
theorem result_24_10_interpretation_read
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      (τ : Ω → NNReal) (H : NNReal) (ω : Ω) :
    (MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H) ↔
          ω ∈ MindFormal.Readiness.answeredFrom E Q bar clearance τ (τ ω + H)) ∧
        (MindFormal.Readiness.understandingTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H) ↔
          ω ∈ MindFormal.Readiness.understoodFrom E Q bar clearance τ (τ ω + H)) :=
  @MindFormal.Readiness.after_event_reads Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ H ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`,
`τ`, `hτ`, `H`. Existing source: Readiness.after_events_measurable. -/
@[clause "24.10" 5]
theorem result_24_10_answer_measurable
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      {τ : Ω → NNReal} (hτ : MeasureTheory.IsStoppingTime E.ground.filtration fun (ω : Ω) => WithTop.some (τ ω))
      (H : NNReal) :
    MeasurableSet {ω : Ω | MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)} ∧
        MeasurableSet {ω : Ω | MindFormal.Readiness.understandingTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)} :=
  @MindFormal.Readiness.after_events_measurable Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`,
`τ`, `hτ`, `H`. Existing source: Readiness.after_events_measurable. -/
@[clause "24.10" 6]
theorem result_24_10_interpretation_measurable
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      {τ : Ω → NNReal} (hτ : MeasureTheory.IsStoppingTime E.ground.filtration fun (ω : Ω) => WithTop.some (τ ω))
      (H : NNReal) :
    MeasurableSet {ω : Ω | MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)} ∧
        MeasurableSet {ω : Ω | MindFormal.Readiness.understandingTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)} :=
  @MindFormal.Readiness.after_events_measurable Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response. Only finiteness of the onset is needed
for this count; native refractory spacing supplies the finite bound. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `τ`,
`o`, `ω`. Existing source: Readiness.preparatory_marks_finite. -/
@[clause "24.10" 7]
theorem result_24_10_preparatory_marks_finite
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (τ : Ω → NNReal) (o : Fin N) (ω : Ω) :
    (MindFormal.Readiness.preparatoryMarks E τ o ω).Finite :=
  @MindFormal.Readiness.preparatory_marks_finite Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E τ o ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `τ`, `hτ`, `L`, `hL`,
`o`. Existing source: Readiness.preparatory_count_measurable. -/
@[clause "24.10" 8]
theorem result_24_10_preparatory_count_measurable
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) {τ : Ω → NNReal}
      (hτ : MeasureTheory.IsStoppingTime E.ground.filtration fun (ω : Ω) => WithTop.some (τ ω)) (L : NNReal)
      (hL : ∀ (ω : Ω), τ ω ≤ L) (o : Fin N) :
    Measurable (MindFormal.Readiness.preparatoryCount E τ o) :=
  @MindFormal.Readiness.preparatory_count_measurable Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E τ hτ L hL o

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response. The selected value-kind delivery is
the original admitted continuous map on its nonnegative input cone; this is measurability,
without an expected-cost assertion. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `τ`, `hτ`, `L`, `hL`, `b`. Existing source:
Readiness.delivered_cost_measurable. -/
@[clause "24.10" 9]
theorem result_24_10_delivered_cost_measurable
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) {τ : Ω → NNReal}
      (hτ : MeasureTheory.IsStoppingTime E.ground.filtration fun (ω : Ω) => WithTop.some (τ ω)) (L : NNReal)
      (hL : ∀ (ω : Ω), τ ω ≤ L) (b : Fin n) :
    Measurable (MindFormal.Readiness.deliveredCost E τ b) :=
  @MindFormal.Readiness.delivered_cost_measurable Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E τ hτ L hL b

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response. E: hτ states the finite stopping
onset. The inner term is conditional expectation given the whole stopped sigma algebra, with no
state-only restart or Markov premise. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`, `τ`, `hτ`, `H`.
Existing source: Readiness.preparation_tower_own_floor. -/
@[clause "24.10" 10]
theorem result_24_10_answer_tower
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      {τ : Ω → NNReal} (hτ : MeasureTheory.IsStoppingTime E.ground.filtration fun (ω : Ω) => WithTop.some (τ ω))
      (H : NNReal) :
    have B : Set Ω := {ω : Ω | MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)};
      have F : Set Ω := {ω : Ω | MindFormal.Readiness.understandingTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)};
      E.ground.μ.real B =
          ∫ (ω : Ω), E.ground.μ[B.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] ω ∂E.ground.μ ∧
        E.ground.μ.real F =
          ∫ (ω : Ω), E.ground.μ[F.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] ω ∂E.ground.μ :=
  @MindFormal.Readiness.preparation_tower_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response. E: hτ states the finite stopping
onset. All failures of preparation remain in the original probability measure. Named parameters
and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`,
`Q`, `bar`, `clearance`, `τ`, `hτ`, `H`. Existing source: Readiness.preparation_tower_own_floor. -/
@[clause "24.10" 11]
theorem result_24_10_false_tower
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      {τ : Ω → NNReal} (hτ : MeasureTheory.IsStoppingTime E.ground.filtration fun (ω : Ω) => WithTop.some (τ ω))
      (H : NNReal) :
    have B : Set Ω := {ω : Ω | MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)};
      have F : Set Ω := {ω : Ω | MindFormal.Readiness.understandingTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)};
      E.ground.μ.real B =
          ∫ (ω : Ω), E.ground.μ[B.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] ω ∂E.ground.μ ∧
        E.ground.μ.real F =
          ∫ (ω : Ω), E.ground.μ[F.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] ω ∂E.ground.μ :=
  @MindFormal.Readiness.preparation_tower_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`,
`control`, `Q`, `bar`, `clearance`, `τ`, `d`. Existing source: Readiness.after_profiles_bounds. -/
@[clause "24.10" 12]
theorem result_24_10_answer_probability
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (τ : Ω → NNReal) (d : D) :
    (∀ (H : NNReal),
          MindFormal.Readiness.responseAfterProfile E Q bar clearance τ d H ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1) ∧
            MindFormal.Readiness.falseAfterProfile control Q bar clearance τ d H ∈
              Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1)) ∧
        Monotone (MindFormal.Readiness.responseAfterProfile E Q bar clearance τ d) ∧
          Monotone (MindFormal.Readiness.falseAfterProfile control Q bar clearance τ d) :=
  @MindFormal.Readiness.after_profiles_bounds Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance τ d

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`,
`control`, `Q`, `bar`, `clearance`, `τ`, `d`. Existing source: Readiness.after_profiles_bounds. -/
@[clause "24.10" 13]
theorem result_24_10_false_probability
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (τ : Ω → NNReal) (d : D) :
    (∀ (H : NNReal),
          MindFormal.Readiness.responseAfterProfile E Q bar clearance τ d H ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1) ∧
            MindFormal.Readiness.falseAfterProfile control Q bar clearance τ d H ∈
              Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1)) ∧
        Monotone (MindFormal.Readiness.responseAfterProfile E Q bar clearance τ d) ∧
          Monotone (MindFormal.Readiness.falseAfterProfile control Q bar clearance τ d) :=
  @MindFormal.Readiness.after_profiles_bounds Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance τ d

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`,
`control`, `Q`, `bar`, `clearance`, `τ`, `d`. Existing source: Readiness.after_profiles_bounds. -/
@[clause "24.10" 14]
theorem result_24_10_answer_monotone
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (τ : Ω → NNReal) (d : D) :
    (∀ (H : NNReal),
          MindFormal.Readiness.responseAfterProfile E Q bar clearance τ d H ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1) ∧
            MindFormal.Readiness.falseAfterProfile control Q bar clearance τ d H ∈
              Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1)) ∧
        Monotone (MindFormal.Readiness.responseAfterProfile E Q bar clearance τ d) ∧
          Monotone (MindFormal.Readiness.falseAfterProfile control Q bar clearance τ d) :=
  @MindFormal.Readiness.after_profiles_bounds Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance τ d

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`,
`control`, `Q`, `bar`, `clearance`, `τ`, `d`. Existing source: Readiness.after_profiles_bounds. -/
@[clause "24.10" 15]
theorem result_24_10_false_monotone
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (τ : Ω → NNReal) (d : D) :
    (∀ (H : NNReal),
          MindFormal.Readiness.responseAfterProfile E Q bar clearance τ d H ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1) ∧
            MindFormal.Readiness.falseAfterProfile control Q bar clearance τ d H ∈
              Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1)) ∧
        Monotone (MindFormal.Readiness.responseAfterProfile E Q bar clearance τ d) ∧
          Monotone (MindFormal.Readiness.falseAfterProfile control Q bar clearance τ d) :=
  @MindFormal.Readiness.after_profiles_bounds Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance τ d

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`,
`control`, `E'`, `control'`, `Q`, `bar`, `clearance`, `τ`. Existing source:
Readiness.selective_after_profile_own_floor. -/
@[clause "24.10" 16]
theorem result_24_10_selective_after_profile_own_floor
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      {D : Type u_5} (E control E' control' : D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (τ : Ω → NNReal) :
    (∀ p ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1),
          ∀ η ∈ Set.Icc (OfNat.ofNat 0) (OfNat.ofNat 1),
            {q : D × NNReal |
                p ≤ MindFormal.Readiness.responseAfterProfile E Q bar clearance τ q.1 q.2 ∧
                  MindFormal.Readiness.falseAfterProfile control Q bar clearance τ q.1 q.2 ≤ η} ⊆
              {q : D × NNReal |
                p ≤ MindFormal.Readiness.responseAfterProfile E' Q bar clearance τ q.1 q.2 ∧
                  MindFormal.Readiness.falseAfterProfile control' Q bar clearance τ q.1 q.2 ≤ η}) ↔
        ∀ (q : D × NNReal),
          MindFormal.Readiness.responseAfterProfile E Q bar clearance τ q.1 q.2 ≤
              MindFormal.Readiness.responseAfterProfile E' Q bar clearance τ q.1 q.2 ∧
            MindFormal.Readiness.falseAfterProfile control' Q bar clearance τ q.1 q.2 ≤
              MindFormal.Readiness.falseAfterProfile control Q bar clearance τ q.1 q.2 :=
  @MindFormal.Readiness.selective_after_profile_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control E' control' Q bar clearance τ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `X`, `D`,
`E`, `control`, `Q`, `bar`, `clearance`, `τ`. Existing source: Readiness.after_profile_preorder. -/
@[clause "24.10" 17]
theorem result_24_10_profile_reflexive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (τ : X → Ω → NNReal) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseAfterProfile (E x) Q bar clearance (τ x) q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseAfterProfile (control x) Q bar clearance (τ x) q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.after_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance τ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `X`, `D`,
`E`, `control`, `Q`, `bar`, `clearance`, `τ`. Existing source: Readiness.after_profile_preorder. -/
@[clause "24.10" 18]
theorem result_24_10_profile_transitive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (τ : X → Ω → NNReal) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseAfterProfile (E x) Q bar clearance (τ x) q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseAfterProfile (control x) Q bar clearance (τ x) q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.after_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance τ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `X`, `D`,
`E`, `control`, `Q`, `bar`, `clearance`, `τ`. Existing source: Readiness.after_profile_preorder. -/
@[clause "24.10" 19]
theorem result_24_10_profile_antisymmetry
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (τ : X → Ω → NNReal) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseAfterProfile (E x) Q bar clearance (τ x) q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseAfterProfile (control x) Q bar clearance (τ x) q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.after_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance τ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`,
`control`, `Q`, `bar`, `clearance`, `d`, `H`. Existing source: Readiness.after_profiles_zero. -/
@[clause "24.10" 20]
theorem result_24_10_zero_answer
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (d : D) (H : NNReal) :
    MindFormal.Readiness.responseAfterProfile E Q bar clearance (fun (_x : Ω) => OfNat.ofNat 0) d H =
          MindFormal.Readiness.responseProfile E Q bar clearance d H ∧
        MindFormal.Readiness.falseAfterProfile control Q bar clearance (fun (_x : Ω) => OfNat.ofNat 0) d H =
          MindFormal.Readiness.falseProfile control Q bar clearance d H :=
  @MindFormal.Readiness.after_profiles_zero Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance d H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: E/control and the compared arms are the existing original complete
preparation experiments on the common probe domain with fixed calibrated triples and announced
onset. E: the original announced rule is shared across the compared changed/control arms;
profile comparisons include all deadlines, confidence zero and every false-alarm tolerance. No
arbitrary future action or distribution over probes is supplied.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `D`, `E`,
`control`, `Q`, `bar`, `clearance`, `d`, `H`. Existing source: Readiness.after_profiles_zero. -/
@[clause "24.10" 21]
theorem result_24_10_zero_false
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {D : Type u_5}
      (E control : D → MindFormal.StateExperiment Ω N n T Λ J) (Q : D → MindFormal.Readiness.Instrument N)
      (bar clearance : ℝ) (d : D) (H : NNReal) :
    MindFormal.Readiness.responseAfterProfile E Q bar clearance (fun (_x : Ω) => OfNat.ofNat 0) d H =
          MindFormal.Readiness.responseProfile E Q bar clearance d H ∧
        MindFormal.Readiness.falseAfterProfile control Q bar clearance (fun (_x : Ω) => OfNat.ofNat 0) d H =
          MindFormal.Readiness.falseProfile control Q bar clearance d H :=
  @MindFormal.Readiness.after_profiles_zero Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 D E control Q bar clearance d H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: the original own-noise StateExperiment, fixed calibrated instrument,
thresholds, native preparation and complete causal returns specify this experiment. tau is its
announced finite onset and H the post-onset duration; the ordinary floor and all native
mechanisms remain. E: hτ is the stated stopping-time onset condition wherever present; for
cost/count measurability only, the displayed deterministic L bounds tau. Preparatory marks are
strictly before onset, and a mark at onset is a response. E: acquired is measurable in the whole
stopped information, and hUse is the entry's uniform almost-sure use chance on every successful
acquired history. Acquisition failures remain; no independence or favorable-state substitution
is assumed. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`, `τ`, `hτ`, `H`, `acquired`, `ha`, `pUse`,
`hUse`. Existing source: Readiness.acquisition_use_lower_own_floor. -/
@[clause "24.10" 22]
theorem result_24_10_acquisition_use_lower_own_floor
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      {τ : Ω → NNReal} (hτ : MeasureTheory.IsStoppingTime E.ground.filtration fun (ω : Ω) => WithTop.some (τ ω))
      (H : NNReal) (acquired : Set Ω) (ha : MeasurableSet[hτ.measurableSpace] acquired) (pUse : ℝ)
      (hUse :
        ∀ᵐ (ω : Ω) ∂E.ground.μ,
          ω ∈ acquired →
            pUse ≤
              E.ground.μ[{ω : Ω |
                        MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)}.indicator
                    fun (_x : Ω) => OfNat.ofNat 1 |
                  hτ.measurableSpace]
                ω) :
    E.ground.μ.real acquired * pUse ≤
        E.ground.μ.real {ω : Ω | MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)} :=
  @MindFormal.Readiness.acquisition_use_lower_own_floor Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ hτ H acquired ha pUse hUse

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: W is the existing homogeneous finite group world, with its member
admissions, constant loadings, completed ground and entering preparation;
a,Q,bar,clearance,tau,H specify the original common instrument. E: tau is a finite stopping
time; the fixed-state branch additionally states that the complete entering state is almost
surely y. Remaining clocks, onset marks and outstanding returns are recovered by the already
proved construction, not supplied as new premises. Named parameters and hypotheses: `Ω`, `A`,
`_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`,
`G`, `W`, `admission`, `constant`, `complete`, `start`, `a`, `Q`, `bar`, `clearance`, `τ`, `hτ`,
`H`. Existing source: HomogeneousGroupWorld.answer_continuation_own_floor. -/
@[clause "24.10"]
theorem result_24_10_answer_continuation
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (a : A)
      (Q : MindFormal.Readiness.Instrument (N a)) (bar clearance : ℝ) {τ : Ω → NNReal}
      (hτ : MeasureTheory.IsStoppingTime G.filtration fun (ω : Ω) => WithTop.some (τ ω)) (H : NNReal) :
    have B : Set Ω := W.answeredAfter admission constant complete start a Q bar clearance τ H;
      have ρ : (s : (W.program admission constant complete start H).State) → ℝ :=
        fun (s : (W.program admission constant complete start H).State) =>
        (W.group admission constant complete start).freshLaw.real
          {w : (j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ) |
            MindFormal.Readiness.answerRead ((W.program admission constant complete start H).readActivity a (s, w))
              ((W.program admission constant complete start H).readRecord a (s, w)) Q bar clearance (OfNat.ofNat 0)
              H.toReal};
      (G.μ[B.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] =ᵐ[G.μ] fun (ω : Ω) =>
          ρ (W.currentState admission constant complete start τ ω)) ∧
        G.μ.real B =
            ∫ (s : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
              ρ s ∂MeasureTheory.Measure.map (W.currentState admission constant complete start τ) G.μ ∧
          ∀ (y : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
            (∀ᵐ (ω : Ω) ∂G.μ, W.currentState admission constant complete start τ ω = y) → G.μ.real B = ρ y :=
  @MindFormal.HomogeneousGroupWorld.answer_continuation_own_floor Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start a Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: W is the existing homogeneous finite group world, with its member
admissions, constant loadings, completed ground and entering preparation;
a,Q,bar,clearance,tau,H specify the original common instrument. E: tau is a finite stopping
time; the fixed-state branch additionally states that the complete entering state is almost
surely y. Remaining clocks, onset marks and outstanding returns are recovered by the already
proved construction, not supplied as new premises. Named parameters and hypotheses: `Ω`, `A`,
`_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`,
`G`, `W`, `admission`, `constant`, `complete`, `start`, `a`, `Q`, `bar`, `clearance`, `τ`, `hτ`,
`H`. Existing source: HomogeneousGroupWorld.answer_continuation_own_floor. -/
@[clause "24.10"]
theorem result_24_10_answer_mixture
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (a : A)
      (Q : MindFormal.Readiness.Instrument (N a)) (bar clearance : ℝ) {τ : Ω → NNReal}
      (hτ : MeasureTheory.IsStoppingTime G.filtration fun (ω : Ω) => WithTop.some (τ ω)) (H : NNReal) :
    have B : Set Ω := W.answeredAfter admission constant complete start a Q bar clearance τ H;
      have ρ : (s : (W.program admission constant complete start H).State) → ℝ :=
        fun (s : (W.program admission constant complete start H).State) =>
        (W.group admission constant complete start).freshLaw.real
          {w : (j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ) |
            MindFormal.Readiness.answerRead ((W.program admission constant complete start H).readActivity a (s, w))
              ((W.program admission constant complete start H).readRecord a (s, w)) Q bar clearance (OfNat.ofNat 0)
              H.toReal};
      (G.μ[B.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] =ᵐ[G.μ] fun (ω : Ω) =>
          ρ (W.currentState admission constant complete start τ ω)) ∧
        G.μ.real B =
            ∫ (s : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
              ρ s ∂MeasureTheory.Measure.map (W.currentState admission constant complete start τ) G.μ ∧
          ∀ (y : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
            (∀ᵐ (ω : Ω) ∂G.μ, W.currentState admission constant complete start τ ω = y) → G.μ.real B = ρ y :=
  @MindFormal.HomogeneousGroupWorld.answer_continuation_own_floor Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start a Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: W is the existing homogeneous finite group world, with its member
admissions, constant loadings, completed ground and entering preparation;
a,Q,bar,clearance,tau,H specify the original common instrument. E: tau is a finite stopping
time; the fixed-state branch additionally states that the complete entering state is almost
surely y. Remaining clocks, onset marks and outstanding returns are recovered by the already
proved construction, not supplied as new premises. Named parameters and hypotheses: `Ω`, `A`,
`_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`,
`G`, `W`, `admission`, `constant`, `complete`, `start`, `a`, `Q`, `bar`, `clearance`, `τ`, `hτ`,
`H`. Existing source: HomogeneousGroupWorld.answer_continuation_own_floor. -/
@[clause "24.10"]
theorem result_24_10_answer_fixed_state
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (a : A)
      (Q : MindFormal.Readiness.Instrument (N a)) (bar clearance : ℝ) {τ : Ω → NNReal}
      (hτ : MeasureTheory.IsStoppingTime G.filtration fun (ω : Ω) => WithTop.some (τ ω)) (H : NNReal) :
    have B : Set Ω := W.answeredAfter admission constant complete start a Q bar clearance τ H;
      have ρ : (s : (W.program admission constant complete start H).State) → ℝ :=
        fun (s : (W.program admission constant complete start H).State) =>
        (W.group admission constant complete start).freshLaw.real
          {w : (j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ) |
            MindFormal.Readiness.answerRead ((W.program admission constant complete start H).readActivity a (s, w))
              ((W.program admission constant complete start H).readRecord a (s, w)) Q bar clearance (OfNat.ofNat 0)
              H.toReal};
      (G.μ[B.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] =ᵐ[G.μ] fun (ω : Ω) =>
          ρ (W.currentState admission constant complete start τ ω)) ∧
        G.μ.real B =
            ∫ (s : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
              ρ s ∂MeasureTheory.Measure.map (W.currentState admission constant complete start τ) G.μ ∧
          ∀ (y : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
            (∀ᵐ (ω : Ω) ∂G.μ, W.currentState admission constant complete start τ ω = y) → G.μ.real B = ρ y :=
  @MindFormal.HomogeneousGroupWorld.answer_continuation_own_floor Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start a Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: W is the existing homogeneous finite group world, with its member
admissions, constant loadings, completed ground and entering preparation;
a,Q,bar,clearance,tau,H specify the original common instrument. E: tau is a finite stopping
time; the fixed-state branch additionally states that the complete entering state is almost
surely y. Remaining clocks, onset marks and outstanding returns are recovered by the already
proved construction, not supplied as new premises. Named parameters and hypotheses: `Ω`, `A`,
`_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`,
`G`, `W`, `admission`, `constant`, `complete`, `start`, `a`, `Q`, `bar`, `clearance`, `τ`, `hτ`,
`H`. Existing source: HomogeneousGroupWorld.false_continuation_own_floor. -/
@[clause "24.10"]
theorem result_24_10_false_continuation
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (a : A)
      (Q : MindFormal.Readiness.Instrument (N a)) (bar clearance : ℝ) {τ : Ω → NNReal}
      (hτ : MeasureTheory.IsStoppingTime G.filtration fun (ω : Ω) => WithTop.some (τ ω)) (H : NNReal) :
    have B : Set Ω := W.understoodAfter admission constant complete start a Q bar clearance τ H;
      have ρ : (s : (W.program admission constant complete start H).State) → ℝ :=
        fun (s : (W.program admission constant complete start H).State) =>
        (W.group admission constant complete start).freshLaw.real
          {w : (j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ) |
            MindFormal.Readiness.understandingRead ((W.program admission constant complete start H).readActivity a (s, w)) Q
              bar clearance (OfNat.ofNat 0) H.toReal};
      (G.μ[B.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] =ᵐ[G.μ] fun (ω : Ω) =>
          ρ (W.currentState admission constant complete start τ ω)) ∧
        G.μ.real B =
            ∫ (s : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
              ρ s ∂MeasureTheory.Measure.map (W.currentState admission constant complete start τ) G.μ ∧
          ∀ (y : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
            (∀ᵐ (ω : Ω) ∂G.μ, W.currentState admission constant complete start τ ω = y) → G.μ.real B = ρ y :=
  @MindFormal.HomogeneousGroupWorld.false_continuation_own_floor Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start a Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: W is the existing homogeneous finite group world, with its member
admissions, constant loadings, completed ground and entering preparation;
a,Q,bar,clearance,tau,H specify the original common instrument. E: tau is a finite stopping
time; the fixed-state branch additionally states that the complete entering state is almost
surely y. Remaining clocks, onset marks and outstanding returns are recovered by the already
proved construction, not supplied as new premises. Named parameters and hypotheses: `Ω`, `A`,
`_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`,
`G`, `W`, `admission`, `constant`, `complete`, `start`, `a`, `Q`, `bar`, `clearance`, `τ`, `hτ`,
`H`. Existing source: HomogeneousGroupWorld.false_continuation_own_floor. -/
@[clause "24.10"]
theorem result_24_10_false_mixture
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (a : A)
      (Q : MindFormal.Readiness.Instrument (N a)) (bar clearance : ℝ) {τ : Ω → NNReal}
      (hτ : MeasureTheory.IsStoppingTime G.filtration fun (ω : Ω) => WithTop.some (τ ω)) (H : NNReal) :
    have B : Set Ω := W.understoodAfter admission constant complete start a Q bar clearance τ H;
      have ρ : (s : (W.program admission constant complete start H).State) → ℝ :=
        fun (s : (W.program admission constant complete start H).State) =>
        (W.group admission constant complete start).freshLaw.real
          {w : (j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ) |
            MindFormal.Readiness.understandingRead ((W.program admission constant complete start H).readActivity a (s, w)) Q
              bar clearance (OfNat.ofNat 0) H.toReal};
      (G.μ[B.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] =ᵐ[G.μ] fun (ω : Ω) =>
          ρ (W.currentState admission constant complete start τ ω)) ∧
        G.μ.real B =
            ∫ (s : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
              ρ s ∂MeasureTheory.Measure.map (W.currentState admission constant complete start τ) G.μ ∧
          ∀ (y : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
            (∀ᵐ (ω : Ω) ∂G.μ, W.currentState admission constant complete start τ ω = y) → G.μ.real B = ρ y :=
  @MindFormal.HomogeneousGroupWorld.false_continuation_own_floor Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start a Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.10; ORDER L33. P: W is the existing homogeneous finite group world, with its member
admissions, constant loadings, completed ground and entering preparation;
a,Q,bar,clearance,tau,H specify the original common instrument. E: tau is a finite stopping
time; the fixed-state branch additionally states that the complete entering state is almost
surely y. Remaining clocks, onset marks and outstanding returns are recovered by the already
proved construction, not supplied as new premises. Named parameters and hypotheses: `Ω`, `A`,
`_inst`, `_inst_1`, `_inst_2`, `N`, `n`, `T`, `Λ`, `_inst_3`, `_inst_4`, `J`, `_inst_5`, `I`,
`G`, `W`, `admission`, `constant`, `complete`, `start`, `a`, `Q`, `bar`, `clearance`, `τ`, `hτ`,
`H`. Existing source: HomogeneousGroupWorld.false_continuation_own_floor. -/
@[clause "24.10"]
theorem result_24_10_false_fixed_state
    {Ω : Type u_1} {A : Type u_2}
      [_inst : MeasurableSpace Ω] [_inst_1 : Fintype A] [_inst_2 : Nonempty A] {N n : A → ℕ} {T : A → Type u_3}
      {Λ : A → Type u_4} [_inst_3 : (a : A) → Fintype (T a)] [_inst_4 : (a : A) → Fintype (Λ a)] {J : Type u_5}
      [_inst_5 : Fintype J] {I : (a : A) → MindFormal.EquationInstance (N a) (n a) (T a) (Λ a) J}
      {G : MindFormal.EquationGround Ω J} (W : MindFormal.HomogeneousGroupWorld I G)
      (admission : ∀ (a : A), MindFormal.InstanceAdmission (I a))
      (constant : (a : A) → MindFormal.ConstantInstanceNoise (I a)) (complete : MindFormal.CompletedEquationGround G)
      (start : (a : A) → MindFormal.EquationStart G (N a) (n a) (T a) (Λ a)) (a : A)
      (Q : MindFormal.Readiness.Instrument (N a)) (bar clearance : ℝ) {τ : Ω → NNReal}
      (hτ : MeasureTheory.IsStoppingTime G.filtration fun (ω : Ω) => WithTop.some (τ ω)) (H : NNReal) :
    have B : Set Ω := W.understoodAfter admission constant complete start a Q bar clearance τ H;
      have ρ : (s : (W.program admission constant complete start H).State) → ℝ :=
        fun (s : (W.program admission constant complete start H).State) =>
        (W.group admission constant complete start).freshLaw.real
          {w : (j : J ⊕ (W.group admission constant complete start).world.Private) → C(NNReal, ℝ) |
            MindFormal.Readiness.understandingRead ((W.program admission constant complete start H).readActivity a (s, w)) Q
              bar clearance (OfNat.ofNat 0) H.toReal};
      (G.μ[B.indicator fun (_x : Ω) => OfNat.ofNat 1 | hτ.measurableSpace] =ᵐ[G.μ] fun (ω : Ω) =>
          ρ (W.currentState admission constant complete start τ ω)) ∧
        G.μ.real B =
            ∫ (s : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
              ρ s ∂MeasureTheory.Measure.map (W.currentState admission constant complete start τ) G.μ ∧
          ∀ (y : MindFormal.CurrentGroupState A N n T Λ W.world.Memory),
            (∀ᵐ (ω : Ω) ∂G.μ, W.currentState admission constant complete start τ ω = y) → G.μ.real B = ρ y :=
  @MindFormal.HomogeneousGroupWorld.false_continuation_own_floor Ω A _inst _inst_1 _inst_2 N n T Λ _inst_3 _inst_4 J _inst_5 I G W admission constant complete start a Q bar clearance τ hτ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion.  Named parameters and
hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `G`, `t`, `ht`, `i`, `b`, `a`. Existing
source: actual_value_accounting. -/
@[clause "24.16" 1]
theorem result_24_16_actual_value_accounting
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T] [_inst_1 : Fintype Λ]
      (G : MindFormal.PhysicalGlobalData N n T Λ) (t : ℝ) (ht : OfNat.ofNat 0 ≤ t) (i : Fin N) (b : Fin n) (a : T) :
    MindFormal.mindValue (DFunLike.coe G.state t) i b a -
          MindFormal.mindValue (DFunLike.coe G.state (OfNat.ofNat 0)) i b a =
        (∫ (s : ℝ) in OfNat.ofNat 0..t,
            G.data.presence (MindFormal.mindTrace (DFunLike.coe G.state s) i) * G.data.η b *
              G.data.response (MindFormal.assembledResidual G.data (G.input s) (DFunLike.coe G.state s) a) b) +
          DFunLike.coe G.driver t.toNNReal (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) :=
  @MindFormal.actual_value_accounting N n T Λ _inst _inst_1 G t ht i b a

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion.  Named parameters and
hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `G`, `t`, `ht`, `i`, `j`, `b`, `a`. Existing
source: actual_pair_contrast. -/
@[clause "24.16" 2]
theorem result_24_16_actual_pair_contrast
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T] [_inst_1 : Fintype Λ]
      (G : MindFormal.PhysicalGlobalData N n T Λ) (t : ℝ) (ht : OfNat.ofNat 0 ≤ t) (i j : Fin N) (b : Fin n) (a : T) :
    MindFormal.mindValue (DFunLike.coe G.state t) i b a - MindFormal.mindValue (DFunLike.coe G.state t) j b a -
          (MindFormal.mindValue (DFunLike.coe G.state (OfNat.ofNat 0)) i b a -
            MindFormal.mindValue (DFunLike.coe G.state (OfNat.ofNat 0)) j b a) =
        (∫ (s : ℝ) in OfNat.ofNat 0..t,
            (G.data.presence (MindFormal.mindTrace (DFunLike.coe G.state s) i) -
                  G.data.presence (MindFormal.mindTrace (DFunLike.coe G.state s) j)) *
                G.data.η b *
              G.data.response (MindFormal.assembledResidual G.data (G.input s) (DFunLike.coe G.state s) a) b) +
          (DFunLike.coe G.driver t.toNNReal (Sum.inr (Sum.inr (Sum.inl (i, b, a)))) -
            DFunLike.coe G.driver t.toNNReal (Sum.inr (Sum.inr (Sum.inl (j, b, a))))) :=
  @MindFormal.actual_pair_contrast N n T Λ _inst _inst_1 G t ht i j b a

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion.  Named parameters and
hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `d`, `u`, `s`, `a`, `b`. Existing source:
Capture.residual_forecast. -/
@[clause "24.16" 3]
theorem result_24_16_residual_forecast
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype Λ]
      (d : MindFormal.MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ) (s : MindFormal.MindState (Fin N) n T Λ) (a : T)
      (b : Fin n) :
    MindFormal.assembledResidual d u s a b = d.reward u b - MindFormal.Capture.forecastRate d s a b :=
  @MindFormal.Capture.residual_forecast N n T Λ _inst d u s a b

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`,
`t`, `p`, `b`, `a`. Existing source: Capture.value_credit_sign. -/
@[clause "24.16" 4]
theorem result_24_16_value_credit_sign
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (p : Fin N) (b : Fin n) (a : T) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      OfNat.ofNat 0 <
          MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t)
            (Sum.inr (Sum.inr (Sum.inl (p, b, a)))) ↔
        OfNat.ofNat 0 <
          G.data.presence (MindFormal.mindTrace (DFunLike.coe G.state t) p) *
            (G.data.η b * G.data.response (MindFormal.assembledResidual G.data (G.input t) (DFunLike.coe G.state t) a) b) :=
  @MindFormal.Capture.value_credit_sign Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t p b a

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: hk is the entry's
identity response comparison and hp its strictly positive credited presence; the complete
changing forecast remains. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `p`, `b`, `a`, `hk`, `hp`. Existing source:
Capture.identity_credit_signs. -/
@[clause "24.16" 5]
theorem result_24_16_identity_positive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (p : Fin N) (b : Fin n) (a : T)
      (hk : ∀ (z : Fin n → ℝ), E.mind.response z = z)
      (hp : OfNat.ofNat 0 < E.mind.presence (MindFormal.mindTrace (DFunLike.coe (E.supportHistory ω).state t) p)) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have v : ℝ :=
        MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t)
          (Sum.inr (Sum.inr (Sum.inl (p, b, a))));
      (OfNat.ofNat 0 < v ↔
          MindFormal.Capture.forecastRate G.data (DFunLike.coe G.state t) a b < G.data.reward (G.input t) b) ∧
        (v = OfNat.ofNat 0 ↔
            G.data.reward (G.input t) b = MindFormal.Capture.forecastRate G.data (DFunLike.coe G.state t) a b) ∧
          (v < OfNat.ofNat 0 ↔
            G.data.reward (G.input t) b < MindFormal.Capture.forecastRate G.data (DFunLike.coe G.state t) a b) :=
  @MindFormal.Capture.identity_credit_signs Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t p b a hk hp

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: hk is the entry's
identity response comparison and hp its strictly positive credited presence; the complete
changing forecast remains. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `p`, `b`, `a`, `hk`, `hp`. Existing source:
Capture.identity_credit_signs. -/
@[clause "24.16" 6]
theorem result_24_16_identity_zero
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (p : Fin N) (b : Fin n) (a : T)
      (hk : ∀ (z : Fin n → ℝ), E.mind.response z = z)
      (hp : OfNat.ofNat 0 < E.mind.presence (MindFormal.mindTrace (DFunLike.coe (E.supportHistory ω).state t) p)) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have v : ℝ :=
        MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t)
          (Sum.inr (Sum.inr (Sum.inl (p, b, a))));
      (OfNat.ofNat 0 < v ↔
          MindFormal.Capture.forecastRate G.data (DFunLike.coe G.state t) a b < G.data.reward (G.input t) b) ∧
        (v = OfNat.ofNat 0 ↔
            G.data.reward (G.input t) b = MindFormal.Capture.forecastRate G.data (DFunLike.coe G.state t) a b) ∧
          (v < OfNat.ofNat 0 ↔
            G.data.reward (G.input t) b < MindFormal.Capture.forecastRate G.data (DFunLike.coe G.state t) a b) :=
  @MindFormal.Capture.identity_credit_signs Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t p b a hk hp

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: hk is the entry's
identity response comparison and hp its strictly positive credited presence; the complete
changing forecast remains. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `p`, `b`, `a`, `hk`, `hp`. Existing source:
Capture.identity_credit_signs. -/
@[clause "24.16" 7]
theorem result_24_16_identity_negative
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (p : Fin N) (b : Fin n) (a : T)
      (hk : ∀ (z : Fin n → ℝ), E.mind.response z = z)
      (hp : OfNat.ofNat 0 < E.mind.presence (MindFormal.mindTrace (DFunLike.coe (E.supportHistory ω).state t) p)) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have v : ℝ :=
        MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t)
          (Sum.inr (Sum.inr (Sum.inl (p, b, a))));
      (OfNat.ofNat 0 < v ↔
          MindFormal.Capture.forecastRate G.data (DFunLike.coe G.state t) a b < G.data.reward (G.input t) b) ∧
        (v = OfNat.ofNat 0 ↔
            G.data.reward (G.input t) b = MindFormal.Capture.forecastRate G.data (DFunLike.coe G.state t) a b) ∧
          (v < OfNat.ofNat 0 ↔
            G.data.reward (G.input t) b < MindFormal.Capture.forecastRate G.data (DFunLike.coe G.state t) a b) :=
  @MindFormal.Capture.identity_credit_signs Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t p b a hk hp

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. P: c,k,H,t,p select
the original IV/V calendar and proposed mark. The earlier-qualification exclusion, native
release interval and priority among ties are all inside the proved equivalence; no prescribed
mark is assumed. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `H`, `c`, `k`, `t`, `p`. Existing source:
Capture.native_selection_iff. -/
@[clause "24.16" 8]
theorem result_24_16_native_selection_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (H : NNReal) (c : Bool) (k : ℕ) (t : ℝ) (p : Fin N) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have S :
        MindFormal.NativeSchedule (fun (t : ℝ) => DFunLike.coe (G.reads.guards c) (DFunLike.coe G.realPath t))
          (fun (t : ℝ) => DFunLike.coe (G.reads.scores c) (DFunLike.coe G.realPath t)) H.toReal (G.pause c) :=
        G.native H.toReal c;
      (S.search k).event = Option.some (t, p) ↔
        S.release k ≤ t ∧
          t ≤ H.toReal ∧
            OfNat.ofNat 0 ≤ DFunLike.coe (G.reads.guards c) (DFunLike.coe G.realPath t) p ∧
              (∀ (s : ℝ),
                  S.release k ≤ s →
                    s < t → ∀ (j : Fin N), DFunLike.coe (G.reads.guards c) (DFunLike.coe G.realPath s) j < OfNat.ofNat 0) ∧
                (∀ (j : Fin N),
                    OfNat.ofNat 0 ≤ DFunLike.coe (G.reads.guards c) (DFunLike.coe G.realPath t) j →
                      DFunLike.coe (G.reads.scores c) (DFunLike.coe G.realPath t) j ≤
                        DFunLike.coe (G.reads.scores c) (DFunLike.coe G.realPath t) p) ∧
                  ∀ (j : Fin N),
                    OfNat.ofNat 0 ≤ DFunLike.coe (G.reads.guards c) (DFunLike.coe G.realPath t) j →
                      DFunLike.coe (G.reads.scores c) (DFunLike.coe G.realPath t) j =
                          DFunLike.coe (G.reads.scores c) (DFunLike.coe G.realPath t) p →
                        p ≤ j :=
  @MindFormal.Capture.native_selection_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω H c k t p

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`,
`t`, `p`. Existing source: Capture.qualifications. -/
@[clause "24.16" 9]
theorem result_24_16_focus_qualification
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (p : Fin N) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      (OfNat.ofNat 0 ≤ DFunLike.coe (G.reads.guards Bool.true) (DFunLike.coe G.realPath t) p ↔
          E.mind.reads.awarenessBar ≤ G.x t p ∧
            E.mind.reads.attentionBar ≤
              DFunLike.coe E.mind.reads.attention
                (DFunLike.coe (MindFormal.physicalReadState p) (DFunLike.coe G.realPath t))) ∧
        (OfNat.ofNat 0 ≤ DFunLike.coe (G.reads.guards Bool.false) (DFunLike.coe G.realPath t) p ↔
          E.mind.reads.outputs p = Bool.true ∧
            E.mind.reads.actionBar ≤
              DFunLike.coe E.mind.reads.output (DFunLike.coe (MindFormal.physicalReadState p) (DFunLike.coe G.realPath t))) :=
  @MindFormal.Capture.qualifications Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t p

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. V qualification does
not add an awareness premise. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `t`, `p`. Existing source:
Capture.qualifications. -/
@[clause "24.16" 10]
theorem result_24_16_action_qualification
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2} {Λ : Type u_3}
      {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (p : Fin N) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      (OfNat.ofNat 0 ≤ DFunLike.coe (G.reads.guards Bool.true) (DFunLike.coe G.realPath t) p ↔
          E.mind.reads.awarenessBar ≤ G.x t p ∧
            E.mind.reads.attentionBar ≤
              DFunLike.coe E.mind.reads.attention
                (DFunLike.coe (MindFormal.physicalReadState p) (DFunLike.coe G.realPath t))) ∧
        (OfNat.ofNat 0 ≤ DFunLike.coe (G.reads.guards Bool.false) (DFunLike.coe G.realPath t) p ↔
          E.mind.reads.outputs p = Bool.true ∧
            E.mind.reads.actionBar ≤
              DFunLike.coe E.mind.reads.output (DFunLike.coe (MindFormal.physicalReadState p) (DFunLike.coe G.realPath t))) :=
  @MindFormal.Capture.qualifications Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t p

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: J,P,dJ,dP,g and Delta are the complete numerator, pool and compared
increments on the declared matched state. E: nonzero or positive denominators, both active
branches and nonnegative numerator/rival increment are exactly the displayed branch conditions.
The entire pool includes every rival; this is a local comparison, not an order of later native
trajectories.  Named parameters and hypotheses: `J`, `P`, `dJ`, `dP`, `hp`, `hp'`. Existing
source: SupportRead.share_change. -/
@[clause "24.16" 11]
theorem result_24_16_share_change
    (J P dJ dP : ℝ) (hp : P ≠ OfNat.ofNat 0) (hp' : P + dP ≠ OfNat.ofNat 0) :
    (J + dJ) / (P + dP) - J / P = (P * dJ - J * dP) / (P * (P + dP)) :=
  @MindFormal.SupportRead.share_change J P dJ dP hp hp'

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: J,P,dJ,dP,g and Delta are the complete numerator, pool and compared
increments on the declared matched state. E: nonzero or positive denominators, both active
branches and nonnegative numerator/rival increment are exactly the displayed branch conditions.
The entire pool includes every rival; this is a local comparison, not an order of later native
trajectories.  Named parameters and hypotheses: `J`, `P`, `dJ`, `dP`, `g`, `hP`, `hP'`, `h0`,
`h1`. Existing source: Capture.active_share_change. -/
@[clause "24.16" 12]
theorem result_24_16_active_share_change
    (J P dJ dP g : ℝ) (hP : P ≠ OfNat.ofNat 0) (hP' : P + dP ≠ OfNat.ofNat 0)
      (h0 : OfNat.ofNat 0 ≤ J / P - g) (h1 : OfNat.ofNat 0 ≤ (J + dJ) / (P + dP) - g) :
    Max.max ((J + dJ) / (P + dP) - g) (OfNat.ofNat 0) - Max.max (J / P - g) (OfNat.ofNat 0) =
        (P * dJ - J * dP) / (P * (P + dP)) :=
  @MindFormal.Capture.active_share_change J P dJ dP g hP hP' h0 h1

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: J,P,dJ,dP,g and Delta are the complete numerator, pool and compared
increments on the declared matched state. E: nonzero or positive denominators, both active
branches and nonnegative numerator/rival increment are exactly the displayed branch conditions.
The entire pool includes every rival; this is a local comparison, not an order of later native
trajectories.  Named parameters and hypotheses: `J`, `P`, `dJ`, `dP`, `g`, `hP`, `hP'`. Existing
source: Capture.clipped_share_change. -/
@[clause "24.16" 13]
theorem result_24_16_clipped_share_change
    (J P dJ dP g : ℝ) (hP : P ≠ OfNat.ofNat 0) (hP' : P + dP ≠ OfNat.ofNat 0) :
    Max.max ((J + dJ) / (P + dP) - g) (OfNat.ofNat 0) - Max.max (J / P - g) (OfNat.ofNat 0) =
        Max.max (J / P - g + (P * dJ - J * dP) / (P * (P + dP))) (OfNat.ofNat 0) - Max.max (J / P - g) (OfNat.ofNat 0) :=
  @MindFormal.Capture.clipped_share_change J P dJ dP g hP hP'

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: J,P,dJ,dP,g and Delta are the complete numerator, pool and compared
increments on the declared matched state. E: nonzero or positive denominators, both active
branches and nonnegative numerator/rival increment are exactly the displayed branch conditions.
The entire pool includes every rival; this is a local comparison, not an order of later native
trajectories.  Named parameters and hypotheses: `J`, `P`, `Δ`, `g`, `hP`, `hP'`, `hJ`, `hΔ`.
Existing source: Capture.single_increment. -/
@[clause "24.16" 14]
theorem result_24_16_single_increment_formula
    (J P Δ g : ℝ) (hP : OfNat.ofNat 0 < P) (hP' : OfNat.ofNat 0 < P + Δ)
      (hJ : OfNat.ofNat 0 ≤ J) (hΔ : OfNat.ofNat 0 ≤ Δ) :
    Max.max (J / (P + Δ) - g) (OfNat.ofNat 0) = Max.max (J / P - g - J * Δ / (P * (P + Δ))) (OfNat.ofNat 0) ∧
        Max.max (J / (P + Δ) - g) (OfNat.ofNat 0) ≤ Max.max (J / P - g) (OfNat.ofNat 0) :=
  @MindFormal.Capture.single_increment J P Δ g hP hP' hJ hΔ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: J,P,dJ,dP,g and Delta are the complete numerator, pool and compared
increments on the declared matched state. E: nonzero or positive denominators, both active
branches and nonnegative numerator/rival increment are exactly the displayed branch conditions.
The entire pool includes every rival; this is a local comparison, not an order of later native
trajectories.  Named parameters and hypotheses: `J`, `P`, `Δ`, `g`, `hP`, `hP'`, `hJ`, `hΔ`.
Existing source: Capture.single_increment. -/
@[clause "24.16" 15]
theorem result_24_16_single_increment_order
    (J P Δ g : ℝ) (hP : OfNat.ofNat 0 < P) (hP' : OfNat.ofNat 0 < P + Δ)
      (hJ : OfNat.ofNat 0 ≤ J) (hΔ : OfNat.ofNat 0 ≤ Δ) :
    Max.max (J / (P + Δ) - g) (OfNat.ofNat 0) = Max.max (J / P - g - J * Δ / (P * (P + Δ))) (OfNat.ofNat 0) ∧
        Max.max (J / (P + Δ) - g) (OfNat.ofNat 0) ≤ Max.max (J / P - g) (OfNat.ofNat 0) :=
  @MindFormal.Capture.single_increment J P Δ g hP hP' hJ hΔ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: alpha is
nonnegative. The admitted positive offset and regularizer supply positive denominators; no rival
is omitted. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `ω`, `t`, `d`, `p`, `α`, `hα`. Existing source:
Capture.target_suppression_iff. -/
@[clause "24.16" 16]
theorem result_24_16_target_suppression_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (d p : Fin N) {α : ℝ} (hα : OfNat.ofNat 0 ≤ α) :
    (E.supportHistory ω).target d t ≤ α ↔
        (E.supportHistory ω).J t d / (E.mind.activity.g + α) -
            MindFormal.restLoad E.mind.activity.σ ((E.supportHistory ω).J t) p ≤
          (E.supportHistory ω).J t p :=
  @MindFormal.Capture.target_suppression_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t d p α hα

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: hg is exactly the
stated bar-plus-offset condition, with its consequences derived from admission. Named parameters
and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`,
`ω`, `t`, `d`, `α`, `hg`. Existing source: Capture.target_suppression_automatic. -/
@[clause "24.16" 17]
theorem result_24_16_target_suppression_automatic
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (d : Fin N) {α : ℝ}
      (hg : OfNat.ofNat 1 ≤ E.mind.activity.g + α) :
    (E.supportHistory ω).target d t ≤ α :=
  @MindFormal.Capture.target_suppression_automatic Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t d α hg

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`,
`t`, `d`, `p`. Existing source: Capture.zero_support_iff. -/
@[clause "24.16" 18]
theorem result_24_16_zero_support_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (t : ℝ) (d p : Fin N) :
    (E.supportHistory ω).target d t = OfNat.ofNat 0 ↔
        (E.supportHistory ω).J t d / E.mind.activity.g -
            MindFormal.restLoad E.mind.activity.σ ((E.supportHistory ω).J t) p ≤
          (E.supportHistory ω).J t p :=
  @MindFormal.Capture.zero_support_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω t d p

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: H bounds the read
interval, hb gives a nonnegative actual innovation allowance, hT bounds the complete moving
target throughout, and hN is the displayed all-time raw cumulative activity innovation bound.
Entering/gap/deadline conditions are retained for the logarithmic consequences. The upper bound
is the sharp exponential form, with twice the allowance, without replacing it by a maximum form.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `H`, `i`, `lo`, `hi`, `b`, `hb`, `hT`, `hN`. Existing source:
Capture.activity_envelope_own. -/
@[clause "24.16" 19]
theorem result_24_16_activity_lower
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (H : NNReal) (i : Fin N) {lo hi b : ℝ} (hb : OfNat.ofNat 0 ≤ b)
      (hT :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal, lo ≤ (E.supportHistory ω).target i s ∧ (E.supportHistory ω).target i s ≤ hi)
      (hN : ∀ s ≤ H, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl i))| ≤ b) :
    ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
        lo + ((E.supportHistory ω).x (OfNat.ofNat 0) i - lo) * Real.exp (-E.mind.activity.ν * t) - OfNat.ofNat 2 * b ≤
            (E.supportHistory ω).x t i ∧
          (E.supportHistory ω).x t i ≤
            hi + ((E.supportHistory ω).x (OfNat.ofNat 0) i - hi) * Real.exp (-E.mind.activity.ν * t) + OfNat.ofNat 2 * b :=
  @MindFormal.Capture.activity_envelope_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω H i lo hi b hb hT hN

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: H bounds the read
interval, hb gives a nonnegative actual innovation allowance, hT bounds the complete moving
target throughout, and hN is the displayed all-time raw cumulative activity innovation bound.
Entering/gap/deadline conditions are retained for the logarithmic consequences. The upper bound
is the sharp exponential form, with twice the allowance, without replacing it by a maximum form.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `H`, `i`, `lo`, `hi`, `b`, `hb`, `hT`, `hN`. Existing source:
Capture.activity_envelope_own. -/
@[clause "24.16" 20]
theorem result_24_16_activity_upper
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (H : NNReal) (i : Fin N) {lo hi b : ℝ} (hb : OfNat.ofNat 0 ≤ b)
      (hT :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal, lo ≤ (E.supportHistory ω).target i s ∧ (E.supportHistory ω).target i s ≤ hi)
      (hN : ∀ s ≤ H, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl i))| ≤ b) :
    ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
        lo + ((E.supportHistory ω).x (OfNat.ofNat 0) i - lo) * Real.exp (-E.mind.activity.ν * t) - OfNat.ofNat 2 * b ≤
            (E.supportHistory ω).x t i ∧
          (E.supportHistory ω).x t i ≤
            hi + ((E.supportHistory ω).x (OfNat.ofNat 0) i - hi) * Real.exp (-E.mind.activity.ν * t) + OfNat.ofNat 2 * b :=
  @MindFormal.Capture.activity_envelope_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω H i lo hi b hb hT hN

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: H bounds the read
interval, hb gives a nonnegative actual innovation allowance, hT bounds the complete moving
target throughout, and hN is the displayed all-time raw cumulative activity innovation bound.
Entering/gap/deadline conditions are retained for the logarithmic consequences. The upper bound
is the sharp exponential form, with twice the allowance, without replacing it by a maximum form.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `H`, `i`, `lo`, `hi`, `b`, `α`, `hb`, `hT`, `hN`, `hstart`, `hgap`, `t`,
`ht`, `hdeadline`. Existing source: Capture.exclusion_deadline_own. -/
@[clause "24.16" 21]
theorem result_24_16_exclusion_deadline_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (H : NNReal) (i : Fin N) {lo hi b α : ℝ} (hb : OfNat.ofNat 0 ≤ b)
      (hT :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal, lo ≤ (E.supportHistory ω).target i s ∧ (E.supportHistory ω).target i s ≤ hi)
      (hN : ∀ s ≤ H, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl i))| ≤ b)
      (hstart : α < (E.supportHistory ω).x (OfNat.ofNat 0) i) (hgap : hi + OfNat.ofNat 2 * b < α) (t : ℝ)
      (ht : t ∈ Set.Icc (OfNat.ofNat 0) H.toReal)
      (hdeadline :
        Real.log (((E.supportHistory ω).x (OfNat.ofNat 0) i - hi) / (α - OfNat.ofNat 2 * b - hi)) / E.mind.activity.ν < t) :
    (E.supportHistory ω).x t i < α :=
  @MindFormal.Capture.exclusion_deadline_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω H i lo hi b α hb hT hN hstart hgap t ht hdeadline

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: H bounds the read
interval, hb gives a nonnegative actual innovation allowance, hT bounds the complete moving
target throughout, and hN is the displayed all-time raw cumulative activity innovation bound.
Entering/gap/deadline conditions are retained for the logarithmic consequences. The upper bound
is the sharp exponential form, with twice the allowance, without replacing it by a maximum form.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `H`, `i`, `lo`, `hi`, `b`, `α`, `hb`, `hT`, `hN`, `hstart`, `hgap`, `t`,
`ht`, `hdeadline`. Existing source: Capture.entry_deadline_own. -/
@[clause "24.16" 22]
theorem result_24_16_entry_deadline_own
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (H : NNReal) (i : Fin N) {lo hi b α : ℝ} (hb : OfNat.ofNat 0 ≤ b)
      (hT :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal, lo ≤ (E.supportHistory ω).target i s ∧ (E.supportHistory ω).target i s ≤ hi)
      (hN : ∀ s ≤ H, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl i))| ≤ b)
      (hstart : (E.supportHistory ω).x (OfNat.ofNat 0) i < α) (hgap : α < lo - OfNat.ofNat 2 * b) (t : ℝ)
      (ht : t ∈ Set.Icc (OfNat.ofNat 0) H.toReal)
      (hdeadline :
        Real.log ((lo - (E.supportHistory ω).x (OfNat.ofNat 0) i) / (lo - α - OfNat.ofNat 2 * b)) / E.mind.activity.ν ≤ t) :
    α ≤ (E.supportHistory ω).x t i :=
  @MindFormal.Capture.entry_deadline_own Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω H i lo hi b α hb hT hN hstart hgap t ht hdeadline

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: hH puts the
certificate within the original reporting horizon and hb gives a positive allowance; the loading
bound is inside the priced bad event, not a fixed path assumption. Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `c`,
`H`, `hH`, `b`, `σ`, `hb`. Existing source: Capture.coordinate_noise_price. -/
@[clause "24.16" 23]
theorem result_24_16_coordinate_noise_price
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (c : MindFormal.CoordinateIndex (Fin N) n T Λ) {H : NNReal}
      (hH : H ≤ E.horizon) {b σ : ℝ} (hb : OfNat.ofNat 0 < b) :
    E.ground.μ.real
          {ω : Ω | (∃ t ≤ H, b ≤ |E.ownPath t ω c|) ∧ E.LinearLoadingBound (MindFormal.Capture.coordinateWeight c) H σ ω} ≤
        MindFormal.ItoFiltration.projectedNoisePrice b σ H :=
  @MindFormal.Capture.coordinate_noise_price Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E c H hH b σ hb

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: hH and the
positive allowance are the stated stopped-noise conditions; common noise can cancel in this
contrast despite nonzero individual loadings. Named parameters and hypotheses: `Ω`, `_inst`,
`N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `c`, `d`, `H`, `hH`, `b`, `σ`,
`hb`. Existing source: Capture.contrast_noise_price. -/
@[clause "24.16" 24]
theorem result_24_16_contrast_noise_price
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (c d : MindFormal.CoordinateIndex (Fin N) n T Λ) {H : NNReal}
      (hH : H ≤ E.horizon) {b σ : ℝ} (hb : OfNat.ofNat 0 < b) :
    E.ground.μ.real
          {ω : Ω |
            (∃ t ≤ H, b ≤ |E.ownPath t ω c - E.ownPath t ω d|) ∧
              E.LinearLoadingBound (MindFormal.Capture.coordinateWeight c - MindFormal.Capture.coordinateWeight d) H σ ω} ≤
        MindFormal.ItoFiltration.projectedNoisePrice b σ H :=
  @MindFormal.Capture.contrast_noise_price Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E c d H hH b σ hb

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion.  Named parameters and
hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `c`,
`d`, `ω`, `s`, `j`. Existing source: Capture.contrast_loading. -/
@[clause "24.16" 25]
theorem result_24_16_contrast_loading
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (c d : MindFormal.CoordinateIndex (Fin N) n T Λ) (ω : Ω) (s : ℝ) (j : J) :
    ∑ k : MindFormal.CoordinateIndex (Fin N) n T Λ,
          (MindFormal.Capture.coordinateWeight c - MindFormal.Capture.coordinateWeight d) k * E.ownLoading ω s k j =
        E.ownLoading ω s c j - E.ownLoading ω s d j :=
  @MindFormal.Capture.contrast_loading Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E c d ω s j

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: b,sigma,H specify the scalar projected innovation bill. The zero-loading
branch costs zero; no zero native-coordinate innovation is asserted. Named parameters and
hypotheses: `b`, `σ`, `H`. Existing source: Capture.noise_price_cases. -/
@[clause "24.16" 26]
theorem result_24_16_zero_price
    (b σ : ℝ) (H : NNReal) :
    (σ = OfNat.ofNat 0 → MindFormal.ItoFiltration.projectedNoisePrice b σ H = OfNat.ofNat 0) ∧
        (σ ≠ OfNat.ofNat 0 →
          MindFormal.ItoFiltration.projectedNoisePrice b σ H =
            OfNat.ofNat 2 * Real.exp (-b ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (σ ^ OfNat.ofNat 2 * H.toReal)))) :=
  @MindFormal.Capture.noise_price_cases b σ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: b,sigma,H specify the scalar projected innovation bill. E: sigma is nonzero
in this branch; the existing expression keeps the full sigma-squared times horizon denominator.
Named parameters and hypotheses: `b`, `σ`, `H`. Existing source: Capture.noise_price_cases. -/
@[clause "24.16" 27]
theorem result_24_16_positive_price
    (b σ : ℝ) (H : NNReal) :
    (σ = OfNat.ofNat 0 → MindFormal.ItoFiltration.projectedNoisePrice b σ H = OfNat.ofNat 0) ∧
        (σ ≠ OfNat.ofNat 0 →
          MindFormal.ItoFiltration.projectedNoisePrice b σ H =
            OfNat.ofNat 2 * Real.exp (-b ^ OfNat.ofNat 2 / (OfNat.ofNat 2 * (σ ^ OfNat.ofNat 2 * H.toReal)))) :=
  @MindFormal.Capture.noise_price_cases b σ H

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. E: the positive
allowances, original certificate horizon, measurable enclosure and its unconditional mass bound
are explicit. Every requested combined-loading condition is tested inside the resulting event;
no independence is assumed. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `K`, `_inst_4`, `a`, `H`, `hH`, `allowance`, `σ`,
`ha`, `enclosure`, `hm`, `ε`, `he`. Existing source: StateExperiment.linear_allowance_event. -/
@[clause "24.16" 28]
theorem result_24_16_linear_allowance_event
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ}
      {T : Type u_2} {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) {K : Type u_5} [_inst_4 : Fintype K]
      (a : K → MindFormal.CoordinateIndex (Fin N) n T Λ → ℝ) {H : NNReal} (hH : H ≤ E.horizon) (allowance σ : K → ℝ)
      (ha : ∀ (k : K), OfNat.ofNat 0 < allowance k) (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
      (he : OfNat.ofNat 1 - ε ≤ E.ground.μ.real enclosure) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ enclosure ∧
            (∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω) ∧
              OfNat.ofNat 1 -
                    Min.min (OfNat.ofNat 1)
                      (ε + ∑ k : K, MindFormal.ItoFiltration.projectedNoisePrice (allowance k) (σ k) H) ≤
                  E.ground.μ.real good ∧
                ∀ ω ∈ good,
                  ∀ (k : K),
                    E.LinearLoadingBound (a k) H (σ k) ω →
                      ∀ t ≤ H,
                        |∑ c : MindFormal.CoordinateIndex (Fin N) n T Λ,
                              a k c * DFunLike.coe (E.own.data.toPhysicalNoiseData.globalData ω).driver t c| <
                          allowance k :=
  @MindFormal.StateExperiment.linear_allowance_event Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E K _inst_4 a H hH allowance σ ha enclosure hm ε he

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: paid and control are the compared complete records and measure/aim their
declared full-record scores. E: hF is monotonicity, halign identifies the aim with F of the
measure on every compared record and hpaid orders measures under the declared coupling. A
mean-only order is not substituted. Named parameters and hypotheses: `Ω`, `R`, `paid`,
`control`, `measure`, `aim`, `F`, `hF`, `halign`, `hpaid`, `ω`. Existing source:
Capture.aligned_aim. -/
@[clause "24.16" 29]
theorem result_24_16_aligned_aim
    {Ω : Type u_1} {R : Type u_2} (paid control : Ω → R) (measure aim : R → ℝ)
      (F : ℝ → ℝ) (hF : Monotone F) (halign : ∀ (r : R), aim r = F (measure r))
      (hpaid : ∀ (ω : Ω), measure (control ω) ≤ measure (paid ω)) (ω : Ω) :
    aim (control ω) ≤ aim (paid ω) :=
  @MindFormal.Capture.aligned_aim Ω R paid control measure aim F hF halign hpaid ω

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: paid/control are the two complete record laws and measure/aim their scores.
E: h identifies the scores on every record. The theorem is the exact Bochner integral identity;
finite-mean interpretation uses the entry's stated integrability. Named parameters and
hypotheses: `R`, `_inst`, `paid`, `control`, `measure`, `aim`, `h`. Existing source:
Capture.identical_aim_differences. -/
@[clause "24.16" 30]
theorem result_24_16_identical_aim_differences
    {R : Type u_1} [_inst : MeasurableSpace R]
      (paid control : MeasureTheory.Measure R) (measure aim : R → ℝ) (h : ∀ (r : R), aim r = measure r) :
    ∫ (r : R), aim r ∂paid - ∫ (r : R), aim r ∂control = ∫ (r : R), measure r ∂paid - ∫ (r : R), measure r ∂control :=
  @MindFormal.Capture.identical_aim_differences R _inst paid control measure aim h

end

section
attribute [local instance] Classical.propDecidable
/-- 24.16; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, or G its complete
original physical realization; its primitive start, ordinary floor, nonlinear vector values, all
native writers, races, clocks and causal returns remain. Coordinates, contents, value kinds and
horizons select the declared calibrated measure/aim read. E: the displayed nonnegative times and
all named comparison conditions are retained exactly for their conclusion. P: aim1 and aim2 are
scoring maps on the same complete original physical history; this is the proved trajectory
identity, without any new aim-driven policy. Named parameters and hypotheses: `Ω`, `_inst`, `N`,
`n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `aim₁`, `aim₂`. Existing source:
Capture.two_aims_one_run. -/
@[clause "24.16" 31]
theorem result_24_16_two_aims_one_run
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (aim₁ aim₂ : MindFormal.PhysicalGlobalData N n T Λ → ℝ) :
    (E.supportHistory ω, aim₁ (E.supportHistory ω)).1.state = (E.supportHistory ω, aim₂ (E.supportHistory ω)).1.state :=
  @MindFormal.Capture.two_aims_one_run Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω aim₁ aim₂

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`. Existing source:
Exercise.contrast_drift. -/
@[clause "24.17" 1]
theorem result_24_17_contrast_drift
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) (t : ℝ) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, j)) -
          MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, k)) =
        G.gain t *
          (((OfNat.ofNat 1 - G.data.β) * MindFormal.actualError G i t + G.data.β * G.x t i) * (G.p t j - G.p t k) -
            G.data.β * G.x t i * (G.W t i j - G.W t i k)) :=
  @MindFormal.Exercise.contrast_drift Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`, `ht`. Existing
source: Exercise.contrast_history. -/
@[clause "24.17" 5]
theorem result_24_17_contrast_history
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t : ℝ} (ht : OfNat.ofNat 0 ≤ t) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      G.W t i j - G.W t i k =
        MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t *
              (G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k) +
            MindFormal.Exercise.forcingDose G i j k t +
          MindFormal.Exercise.dampedNoise G i j k t :=
  @MindFormal.Exercise.contrast_history Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t ht

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`, `b`, `ht`, `hN`.
Existing source: Exercise.contrast_noise_bound. -/
@[clause "24.17" 6]
theorem result_24_17_contrast_noise_bound
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t b : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hN :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          |MindFormal.ProjectedHistory.noise (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s| ≤ b) :
    |MindFormal.Exercise.dampedNoise (E.supportHistory ω) i j k t| ≤ OfNat.ofNat 2 * b :=
  @MindFormal.Exercise.contrast_noise_bound Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t b ht hN

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`. Existing source:
Exercise.contrast_drift_signs. -/
@[clause "24.17" 2]
theorem result_24_17_drift_positive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) (t : ℝ) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have D : ℝ :=
        MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, j)) -
          MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, k));
      have F : ℝ :=
        ((OfNat.ofNat 1 - G.data.β) * MindFormal.actualError G i t + G.data.β * G.x t i) * (G.p t j - G.p t k) -
          G.data.β * G.x t i * (G.W t i j - G.W t i k);
      (OfNat.ofNat 0 < D ↔ OfNat.ofNat 0 < F) ∧
        (D = OfNat.ofNat 0 ↔ F = OfNat.ofNat 0) ∧ (D < OfNat.ofNat 0 ↔ F < OfNat.ofNat 0) :=
  @MindFormal.Exercise.contrast_drift_signs Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`. Existing source:
Exercise.contrast_drift_signs. -/
@[clause "24.17" 3]
theorem result_24_17_drift_zero
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) (t : ℝ) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have D : ℝ :=
        MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, j)) -
          MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, k));
      have F : ℝ :=
        ((OfNat.ofNat 1 - G.data.β) * MindFormal.actualError G i t + G.data.β * G.x t i) * (G.p t j - G.p t k) -
          G.data.β * G.x t i * (G.W t i j - G.W t i k);
      (OfNat.ofNat 0 < D ↔ OfNat.ofNat 0 < F) ∧
        (D = OfNat.ofNat 0 ↔ F = OfNat.ofNat 0) ∧ (D < OfNat.ofNat 0 ↔ F < OfNat.ofNat 0) :=
  @MindFormal.Exercise.contrast_drift_signs Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`. Existing source:
Exercise.contrast_drift_signs. -/
@[clause "24.17" 4]
theorem result_24_17_drift_negative
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) (t : ℝ) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have D : ℝ :=
        MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, j)) -
          MindFormal.assembledDrift G.data (G.input t) (G.pulse t) (DFunLike.coe G.state t) (Sum.inl (i, k));
      have F : ℝ :=
        ((OfNat.ofNat 1 - G.data.β) * MindFormal.actualError G i t + G.data.β * G.x t i) * (G.p t j - G.p t k) -
          G.data.β * G.x t i * (G.W t i j - G.W t i k);
      (OfNat.ofNat 0 < D ↔ OfNat.ofNat 0 < F) ∧
        (D = OfNat.ofNat 0 ↔ F = OfNat.ofNat 0) ∧ (D < OfNat.ofNat 0 ↔ F < OfNat.ofNat 0) :=
  @MindFormal.Exercise.contrast_drift_signs Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: need is the declared signed threshold; each displayed
center/margin test is the entry's sufficient endpoint condition, not an assumed state evolution.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`, `b`, `need`, `ht`, `hN`. Existing source:
Exercise.endpoint_tests. -/
@[clause "24.17" 7]
theorem result_24_17_retention_sufficient
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t b need : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hN :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          |MindFormal.ProjectedHistory.noise (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s| ≤ b) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have r : ℝ := MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t;
      have w0 : ℝ := G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k;
      (need ≤ r * w0 + MindFormal.Exercise.forcingDose G i j k t - OfNat.ofNat 2 * b → need ≤ G.W t i j - G.W t i k) ∧
        (r * w0 + MindFormal.Exercise.forcingDose G i j k t + OfNat.ofNat 2 * b < need → G.W t i j - G.W t i k < need) ∧
          ((OfNat.ofNat 1 - r) * w0 + OfNat.ofNat 2 * b < MindFormal.Exercise.forcingDose G i j k t →
            w0 < G.W t i j - G.W t i k) :=
  @MindFormal.Exercise.endpoint_tests Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t b need ht hN

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: need is the declared signed threshold; each displayed
center/margin test is the entry's sufficient endpoint condition, not an assumed state evolution.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`, `b`, `need`, `ht`, `hN`. Existing source:
Exercise.endpoint_tests. -/
@[clause "24.17" 8]
theorem result_24_17_loss_sufficient
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t b need : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hN :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          |MindFormal.ProjectedHistory.noise (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s| ≤ b) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have r : ℝ := MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t;
      have w0 : ℝ := G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k;
      (need ≤ r * w0 + MindFormal.Exercise.forcingDose G i j k t - OfNat.ofNat 2 * b → need ≤ G.W t i j - G.W t i k) ∧
        (r * w0 + MindFormal.Exercise.forcingDose G i j k t + OfNat.ofNat 2 * b < need → G.W t i j - G.W t i k < need) ∧
          ((OfNat.ofNat 1 - r) * w0 + OfNat.ofNat 2 * b < MindFormal.Exercise.forcingDose G i j k t →
            w0 < G.W t i j - G.W t i k) :=
  @MindFormal.Exercise.endpoint_tests Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t b need ht hN

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: need is the declared signed threshold; each displayed
center/margin test is the entry's sufficient endpoint condition, not an assumed state evolution.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`, `b`, `need`, `ht`, `hN`. Existing source:
Exercise.endpoint_tests. -/
@[clause "24.17" 9]
theorem result_24_17_strengthening_sufficient
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t b need : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hN :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          |MindFormal.ProjectedHistory.noise (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s| ≤ b) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have r : ℝ := MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t;
      have w0 : ℝ := G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k;
      (need ≤ r * w0 + MindFormal.Exercise.forcingDose G i j k t - OfNat.ofNat 2 * b → need ≤ G.W t i j - G.W t i k) ∧
        (r * w0 + MindFormal.Exercise.forcingDose G i j k t + OfNat.ofNat 2 * b < need → G.W t i j - G.W t i k < need) ∧
          ((OfNat.ofNat 1 - r) * w0 + OfNat.ofNat 2 * b < MindFormal.Exercise.forcingDose G i j k t →
            w0 < G.W t i j - G.W t i k) :=
  @MindFormal.Exercise.endpoint_tests Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t b need ht hN

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. The actual damped innovation is retained instead of
replacing it by a deterministic mean. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`, `need`, `ht`.
Existing source: Exercise.exact_endpoint_tests. -/
@[clause "24.17" 10]
theorem result_24_17_retention_exact
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t need : ℝ} (ht : OfNat.ofNat 0 ≤ t) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have r : ℝ := MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t;
      have w0 : ℝ := G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k;
      (need ≤ G.W t i j - G.W t i k ↔
          need ≤ r * w0 + MindFormal.Exercise.forcingDose G i j k t + MindFormal.Exercise.dampedNoise G i j k t) ∧
        (G.W t i j - G.W t i k < need ↔
            r * w0 + MindFormal.Exercise.forcingDose G i j k t + MindFormal.Exercise.dampedNoise G i j k t < need) ∧
          (w0 < G.W t i j - G.W t i k ↔
            (OfNat.ofNat 1 - r) * w0 <
              MindFormal.Exercise.forcingDose G i j k t + MindFormal.Exercise.dampedNoise G i j k t) :=
  @MindFormal.Exercise.exact_endpoint_tests Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t need ht

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. The actual damped innovation is retained instead of
replacing it by a deterministic mean. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`, `need`, `ht`.
Existing source: Exercise.exact_endpoint_tests. -/
@[clause "24.17" 11]
theorem result_24_17_loss_exact
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t need : ℝ} (ht : OfNat.ofNat 0 ≤ t) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have r : ℝ := MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t;
      have w0 : ℝ := G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k;
      (need ≤ G.W t i j - G.W t i k ↔
          need ≤ r * w0 + MindFormal.Exercise.forcingDose G i j k t + MindFormal.Exercise.dampedNoise G i j k t) ∧
        (G.W t i j - G.W t i k < need ↔
            r * w0 + MindFormal.Exercise.forcingDose G i j k t + MindFormal.Exercise.dampedNoise G i j k t < need) ∧
          (w0 < G.W t i j - G.W t i k ↔
            (OfNat.ofNat 1 - r) * w0 <
              MindFormal.Exercise.forcingDose G i j k t + MindFormal.Exercise.dampedNoise G i j k t) :=
  @MindFormal.Exercise.exact_endpoint_tests Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t need ht

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. The actual damped innovation is retained instead of
replacing it by a deterministic mean. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`,
`T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`, `need`, `ht`.
Existing source: Exercise.exact_endpoint_tests. -/
@[clause "24.17" 12]
theorem result_24_17_strengthening_exact
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t need : ℝ} (ht : OfNat.ofNat 0 ≤ t) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have r : ℝ := MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t;
      have w0 : ℝ := G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k;
      (need ≤ G.W t i j - G.W t i k ↔
          need ≤ r * w0 + MindFormal.Exercise.forcingDose G i j k t + MindFormal.Exercise.dampedNoise G i j k t) ∧
        (G.W t i j - G.W t i k < need ↔
            r * w0 + MindFormal.Exercise.forcingDose G i j k t + MindFormal.Exercise.dampedNoise G i j k t < need) ∧
          (w0 < G.W t i j - G.W t i k ↔
            (OfNat.ofNat 1 - r) * w0 <
              MindFormal.Exercise.forcingDose G i j k t + MindFormal.Exercise.dampedNoise G i j k t) :=
  @MindFormal.Exercise.exact_endpoint_tests Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t need ht

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: the displayed hF is the entry's signed pointwise lower
or upper forcing condition. Integrability of the actual writer is derived; an externally chosen
upper envelope has its displayed interval-integrability hold. No constant gain, constant
receiver rate or continuous awareness is substituted.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`,
`w`, `ht`, `hF`. Existing source: Exercise.forcing_dose_lower. -/
@[clause "24.17" 13]
theorem result_24_17_forcing_dose_lower
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t w : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hF :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          MindFormal.ProjectedHistory.loss (E.supportHistory ω) i s * w ≤
            MindFormal.ProjectedHistory.forcing (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s) :
    (OfNat.ofNat 1 - MindFormal.doseRetention (MindFormal.ProjectedHistory.loss (E.supportHistory ω) i) t) * w ≤
        MindFormal.Exercise.forcingDose (E.supportHistory ω) i j k t :=
  @MindFormal.Exercise.forcing_dose_lower Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t w ht hF

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: the displayed hF is the entry's signed pointwise lower
or upper forcing condition. Integrability of the actual writer is derived; an externally chosen
upper envelope has its displayed interval-integrability hold. No constant gain, constant
receiver rate or continuous awareness is substituted.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`,
`w`, `ht`, `hF`. Existing source: Exercise.forcing_dose_upper. -/
@[clause "24.17" 14]
theorem result_24_17_forcing_dose_upper
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t w : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hF :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          MindFormal.ProjectedHistory.forcing (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s ≤
            MindFormal.ProjectedHistory.loss (E.supportHistory ω) i s * w) :
    MindFormal.Exercise.forcingDose (E.supportHistory ω) i j k t ≤
        (OfNat.ofNat 1 - MindFormal.doseRetention (MindFormal.ProjectedHistory.loss (E.supportHistory ω) i) t) * w :=
  @MindFormal.Exercise.forcing_dose_upper Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t w ht hF

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: the displayed hF is the entry's signed pointwise lower
or upper forcing condition. Integrability of the actual writer is derived; an externally chosen
upper envelope has its displayed interval-integrability hold. No constant gain, constant
receiver rate or continuous awareness is substituted.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`,
`b`, `w`, `ht`, `hN`. Existing source: Exercise.forcing_comparisons. -/
@[clause "24.17" 15]
theorem result_24_17_forcing_lower_comparison
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t b w : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hN :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          |MindFormal.ProjectedHistory.noise (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s| ≤ b) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have r : ℝ := MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t;
      have w0 : ℝ := G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k;
      ((∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
            MindFormal.ProjectedHistory.loss G i s * w ≤
              MindFormal.ProjectedHistory.forcing G i (MindFormal.Exercise.direction j k) s) →
          r * w0 + (OfNat.ofNat 1 - r) * w - OfNat.ofNat 2 * b ≤ G.W t i j - G.W t i k) ∧
        ((∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
            MindFormal.ProjectedHistory.forcing G i (MindFormal.Exercise.direction j k) s ≤
              MindFormal.ProjectedHistory.loss G i s * w) →
          G.W t i j - G.W t i k ≤ r * w0 + (OfNat.ofNat 1 - r) * w + OfNat.ofNat 2 * b) :=
  @MindFormal.Exercise.forcing_comparisons Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t b w ht hN

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: the displayed hF is the entry's signed pointwise lower
or upper forcing condition. Integrability of the actual writer is derived; an externally chosen
upper envelope has its displayed interval-integrability hold. No constant gain, constant
receiver rate or continuous awareness is substituted.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`,
`b`, `w`, `ht`, `hN`. Existing source: Exercise.forcing_comparisons. -/
@[clause "24.17" 16]
theorem result_24_17_forcing_upper_comparison
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t b w : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hN :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          |MindFormal.ProjectedHistory.noise (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s| ≤ b) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have r : ℝ := MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t;
      have w0 : ℝ := G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k;
      ((∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
            MindFormal.ProjectedHistory.loss G i s * w ≤
              MindFormal.ProjectedHistory.forcing G i (MindFormal.Exercise.direction j k) s) →
          r * w0 + (OfNat.ofNat 1 - r) * w - OfNat.ofNat 2 * b ≤ G.W t i j - G.W t i k) ∧
        ((∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
            MindFormal.ProjectedHistory.forcing G i (MindFormal.Exercise.direction j k) s ≤
              MindFormal.ProjectedHistory.loss G i s * w) →
          G.W t i j - G.W t i k ≤ r * w0 + (OfNat.ofNat 1 - r) * w + OfNat.ofNat 2 * b) :=
  @MindFormal.Exercise.forcing_comparisons Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t b w ht hN

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: hC states exact equality of actual sender presences on
the interval; no receiver-error or reward hold is added. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`,
`ht`, `hC`. Existing source: Exercise.absent_forcing_dose. -/
@[clause "24.17" 17]
theorem result_24_17_absent_forcing_dose
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hC : ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, (E.supportHistory ω).p s j = (E.supportHistory ω).p s k) :
    MindFormal.Exercise.forcingDose (E.supportHistory ω) i j k t = OfNat.ofNat 0 :=
  @MindFormal.Exercise.absent_forcing_dose Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t ht hC

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: hz makes the requested homogeneous fraction strictly
positive; the theorem retains the realized dose instead of an assumed constant rate. Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `ω`, `i`, `t`, `z`, `hz`. Existing source: Exercise.retained_fraction_iff. -/
@[clause "24.17" 18]
theorem result_24_17_retained_fraction_iff
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (t : ℝ) {z : ℝ} (hz : OfNat.ofNat 0 < z) :
    z ≤ MindFormal.doseRetention (MindFormal.ProjectedHistory.loss (E.supportHistory ω) i) t ↔
        ∫ (s : ℝ) in OfNat.ofNat 0..t, MindFormal.ProjectedHistory.loss (E.supportHistory ω) i s ≤ -Real.log z :=
  @MindFormal.Exercise.retained_fraction_iff Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i t z hz

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: hα is the positive awareness bar. Residence includes
interrupted visits and uses the actual receiver path. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `t`, `α`,
`ht`, `hα`. Existing source: Exercise.receiver_residence. -/
@[clause "24.17" 19]
theorem result_24_17_receiver_residence
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) {t α : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hα : OfNat.ofNat 0 < α) :
    E.mind.β * E.mind.gain (OfNat.ofNat 0) * α *
          MindFormal.awarenessResidence (fun (s : ℝ) => (E.supportHistory ω).x s i) α t ≤
        ∫ (s : ℝ) in OfNat.ofNat 0..t, MindFormal.ProjectedHistory.loss (E.supportHistory ω) i s :=
  @MindFormal.Exercise.receiver_residence Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i t α ht hα

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: the displayed hF is the entry's signed pointwise lower
or upper forcing condition. Integrability of the actual writer is derived; an externally chosen
upper envelope has its displayed interval-integrability hold. No constant gain, constant
receiver rate or continuous awareness is substituted.  Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`,
`ht`, `upper`, `hu`, `hF`. Existing source: Exercise.forcing_envelope. -/
@[clause "24.17" 20]
theorem result_24_17_forcing_envelope
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t : ℝ} (ht : OfNat.ofNat 0 ≤ t) (upper : ℝ → ℝ)
      (hu : IntervalIntegrable upper MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) t)
      (hF :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          MindFormal.ProjectedHistory.forcing (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s ≤ upper s) :
    MindFormal.Exercise.forcingDose (E.supportHistory ω) i j k t ≤
        ∫ (s : ℝ) in OfNat.ofNat 0..t,
          MindFormal.doseKernel (MindFormal.ProjectedHistory.loss (E.supportHistory ω) i) t s * upper s :=
  @MindFormal.Exercise.forcing_envelope Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t ht upper hu hF

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: the displayed hF is the entry's signed pointwise lower
or upper forcing condition. Integrability of the actual writer is derived; an externally chosen
upper envelope has its displayed interval-integrability hold. No constant gain, constant
receiver rate or continuous awareness is substituted. E: the positive initial orientation,
positive awareness bar, gap after the discounted forcing and noise bill, and actual residence
deadline are the displayed sufficient-loss conditions. Named parameters and hypotheses: `Ω`,
`_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`,
`α`, `b`, `need`, `ht`, `hα`, `hN`, `upper`, `hu`, `hF`, `hstart`. Existing source:
Exercise.exposure_deadline. -/
@[clause "24.17" 21]
theorem result_24_17_exposure_deadline
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t α b need : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hα : OfNat.ofNat 0 < α)
      (hN :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          |MindFormal.ProjectedHistory.noise (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s| ≤ b)
      (upper : ℝ → ℝ) (hu : IntervalIntegrable upper MeasureTheory.MeasureSpace.volume (OfNat.ofNat 0) t)
      (hF :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          MindFormal.ProjectedHistory.forcing (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s ≤ upper s)
      (hstart : OfNat.ofNat 0 < (E.supportHistory ω).W (OfNat.ofNat 0) i j - (E.supportHistory ω).W (OfNat.ofNat 0) i k) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      have bill : ℝ :=
        (∫ (s : ℝ) in OfNat.ofNat 0..t, MindFormal.doseKernel (MindFormal.ProjectedHistory.loss G i) t s * upper s) +
          OfNat.ofNat 2 * b;
      bill < need →
        Real.log ((G.W (OfNat.ofNat 0) i j - G.W (OfNat.ofNat 0) i k) / (need - bill)) /
              (E.mind.β * E.mind.gain (OfNat.ofNat 0) * α) <
            MindFormal.awarenessResidence (fun (s : ℝ) => G.x s i) α t →
          G.W t i j - G.W t i k < need :=
  @MindFormal.Exercise.exposure_deadline Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t α b need ht hα hN upper hu hF hstart

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: hC is equal sender presence; positive initial
orientation, positive awareness bar, gap above twice the allowance and the actual occupied-time
deadline are retained. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `ω`, `i`, `j`, `k`, `t`, `α`, `b`, `need`, `ht`, `hα`,
`hN`, `hC`, `hstart`, `hgap`, `hdeadline`. Existing source: Exercise.absent_exposure_deadline. -/
@[clause "24.17" 22]
theorem result_24_17_absent_exposure_deadline
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i j k : Fin N) {t α b need : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hα : OfNat.ofNat 0 < α)
      (hN :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          |MindFormal.ProjectedHistory.noise (E.supportHistory ω) i (MindFormal.Exercise.direction j k) s| ≤ b)
      (hC : ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, (E.supportHistory ω).p s j = (E.supportHistory ω).p s k)
      (hstart : OfNat.ofNat 0 < (E.supportHistory ω).W (OfNat.ofNat 0) i j - (E.supportHistory ω).W (OfNat.ofNat 0) i k)
      (hgap : OfNat.ofNat 2 * b < need)
      (hdeadline :
        Real.log
              (((E.supportHistory ω).W (OfNat.ofNat 0) i j - (E.supportHistory ω).W (OfNat.ofNat 0) i k) /
                (need - OfNat.ofNat 2 * b)) /
            (E.mind.β * E.mind.gain (OfNat.ofNat 0) * α) <
          MindFormal.awarenessResidence (fun (s : ℝ) => (E.supportHistory ω).x s i) α t) :
    (E.supportHistory ω).W t i j - (E.supportHistory ω).W t i k < need :=
  @MindFormal.Exercise.absent_exposure_deadline Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E ω i j k t α b need ht hα hN hC hstart hgap hdeadline

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. E: H is within the original reporting horizon, b is
positive, and the measurable enclosure has its stated unconditional mass and combined-loading
bound. A zero combined loading is free even when individual coordinate loadings are nonzero.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `i`, `j`, `k`, `H`, `hH`, `b`, `σ`, `ε`, `hb`, `enclosure`, `hm`, `he`, `hl`.
Existing source: Exercise.contrast_certificate. -/
@[clause "24.17" 23]
theorem result_24_17_contrast_certificate
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (i j k : Fin N) {H : NNReal} (hH : H ≤ E.horizon) {b σ ε : ℝ}
      (hb : OfNat.ofNat 0 < b) (enclosure : Set Ω) (hm : MeasurableSet enclosure)
      (he : OfNat.ofNat 1 - ε ≤ E.ground.μ.real enclosure)
      (hl :
        ∀ ω ∈ enclosure,
          E.LinearLoadingBound (MindFormal.ProjectedHistory.rowFunctional i (MindFormal.Exercise.direction j k)) H σ ω) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ enclosure ∧
            OfNat.ofNat 1 - Min.min (OfNat.ofNat 1) (ε + MindFormal.ItoFiltration.projectedNoisePrice b σ H) ≤
                E.ground.μ.real good ∧
              ∀ ω ∈ good,
                ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                  |MindFormal.Exercise.dampedNoise (E.supportHistory ω) i j k t| ≤ OfNat.ofNat 2 * b :=
  @MindFormal.Exercise.contrast_certificate Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E i j k H hH b σ ε hb enclosure hm he hl

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. P: fixed deterministic finite projection coordinates
include the zero-dimensional complement. E: the displayed projection-noise, forcing, desired
norm and finite-horizon loading/enclosure conditions are exactly those requested by the entry.
These are the existing L26 vector statements, directly restated. Named parameters and
hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`, `_inst_3`,
`_inst_4`, `E`, `ω`, `i`, `b`, `t`, `allowance`, `ht`, `hb`. Existing source:
ProjectedHistory.vector_bill_own. -/
@[clause "24.17" 24]
theorem result_24_17_vector_bill_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t allowance : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      ‖MindFormal.ProjectedHistory.vector G i b t‖ ≤
        MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t *
              ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖ +
            MindFormal.forcingBill (MindFormal.ProjectedHistory.loss G i) (MindFormal.ProjectedHistory.vectorForcing G i b)
              t +
          OfNat.ofNat 2 * allowance :=
  @MindFormal.ProjectedHistory.vector_bill_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t allowance ht hb

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. P: fixed deterministic finite projection coordinates
include the zero-dimensional complement. E: the displayed projection-noise, forcing, desired
norm and finite-horizon loading/enclosure conditions are exactly those requested by the entry.
These are the existing L26 vector statements, directly restated. Named parameters and
hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`, `_inst_3`,
`_inst_4`, `E`, `ω`, `i`, `b`, `t`, `allowance`, `ℓ`, `ht`, `hb`, `hf`. Existing source:
ProjectedHistory.vector_approx_own. -/
@[clause "24.17" 25]
theorem result_24_17_vector_approx_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t allowance ℓ : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
      (hf :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t,
          have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
          |(OfNat.ofNat 1 - G.data.β) * MindFormal.actualError G i s + G.data.β * G.x s i| *
              ‖MindFormal.ProjectedHistory.presenceVector G b s‖ ≤
            G.data.β * G.x s i * ℓ) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      ‖MindFormal.ProjectedHistory.vector G i b t‖ ≤
        MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t *
              ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖ +
            ℓ * (OfNat.ofNat 1 - MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t) +
          OfNat.ofNat 2 * allowance :=
  @MindFormal.ProjectedHistory.vector_approx_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t allowance ℓ ht hb hf

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. P: fixed deterministic finite projection coordinates
include the zero-dimensional complement. E: the displayed projection-noise, forcing, desired
norm and finite-horizon loading/enclosure conditions are exactly those requested by the entry.
These are the existing L26 vector statements, directly restated. Named parameters and
hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`, `_inst_3`,
`_inst_4`, `E`, `ω`, `i`, `b`, `t`, `allowance`, `need`, `ht`, `hb`, `hn`. Existing source:
ProjectedHistory.vector_necessary_own. -/
@[clause "24.17" 26]
theorem result_24_17_vector_necessary_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} [_inst_3 : MeasurableSpace Ω]
      [_inst_4 : Fintype J] (E : MindFormal.StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N) (b : D → Fin N → ℝ)
      {t allowance need : ℝ} (ht : OfNat.ofNat 0 ≤ t)
      (hb :
        ∀ s ∈ Set.Icc (OfNat.ofNat 0) t, ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) i b s‖ ≤ allowance)
      (hn : need ≤ ‖MindFormal.ProjectedHistory.vector (E.supportHistory ω) i b t‖) :
    have G : MindFormal.PhysicalGlobalData N n T Λ := E.supportHistory ω;
      Max.max (OfNat.ofNat 0)
          (need -
              MindFormal.doseRetention (MindFormal.ProjectedHistory.loss G i) t *
                ‖MindFormal.ProjectedHistory.vector G i b (OfNat.ofNat 0)‖ -
            OfNat.ofNat 2 * allowance) ≤
        MindFormal.forcingBill (MindFormal.ProjectedHistory.loss G i) (MindFormal.ProjectedHistory.vectorForcing G i b) t :=
  @MindFormal.ProjectedHistory.vector_necessary_own N n T Λ _inst _inst_1 D _inst_2 Ω J _inst_3 _inst_4 E ω i b t allowance need ht hb hn

end

section
attribute [local instance] Classical.propDecidable
/-- 24.17; ORDER L33. P: E is any original admitted own-noise StateExperiment and omega,i,j,k,t
select its complete relation-row contrast. Its ordinary floor, full receiver error, all vector
value horizons, gain, native focus, acts and causal returns continue. The contrast orientation
is signed, and its prediction and binding writers both remain. E: ht is nonnegative time; hN
where present is exactly the entry's all-time projected-innovation allowance, without
independence from the realized dose. P: fixed deterministic finite projection coordinates
include the zero-dimensional complement. E: the displayed projection-noise, forcing, desired
norm and finite-horizon loading/enclosure conditions are exactly those requested by the entry.
These are the existing L26 vector statements, directly restated. Named parameters and
hypotheses: `N`, `n`, `T`, `Λ`, `_inst`, `_inst_1`, `D`, `_inst_2`, `Ω`, `J`, `R`, `_inst_3`,
`_inst_4`, `_inst_5`, `E`, `receiver`, `b`, `H`, `hH`, `allowance`, `σ`, `ha`, `enclosure`,
`hm`, `ε`, `he`, `hl`. Existing source: ProjectedHistory.vector_allowance_event_own. -/
@[clause "24.17" 27]
theorem result_24_17_vector_allowance_event_own
    {N n : ℕ} {T : Type u_1} {Λ : Type u_2} [_inst : Fintype T]
      [_inst_1 : Fintype Λ] {D : Type u_3} [_inst_2 : Fintype D] {Ω : Type u_4} {J : Type u_5} {R : Type u_6}
      [_inst_3 : MeasurableSpace Ω] [_inst_4 : Fintype J] [_inst_5 : Fintype R] (E : MindFormal.StateExperiment Ω N n T Λ J)
      (receiver : R → Fin N) (b : R → D → Fin N → ℝ) {H : NNReal} (hH : H ≤ E.horizon) (allowance σ : R → D → ℝ)
      (ha : ∀ (r : R) (d : D), OfNat.ofNat 0 < allowance r d) (enclosure : Set Ω) (hm : MeasurableSet enclosure) {ε : ℝ}
      (he : OfNat.ofNat 1 - ε ≤ E.ground.μ.real enclosure)
      (hl :
        ∀ ω ∈ enclosure,
          ∀ (r : R) (d : D),
            E.LinearLoadingBound (MindFormal.ProjectedHistory.rowFunctional (receiver r) (b r d)) H (σ r d) ω) :
    ∃ (good : Set Ω),
        MeasurableSet good ∧
          good ⊆ enclosure ∧
            OfNat.ofNat 1 -
                  Min.min (OfNat.ofNat 1)
                    (ε + ∑ rd : R × D, MindFormal.ItoFiltration.projectedNoisePrice (allowance rd.1 rd.2) (σ rd.1 rd.2) H) ≤
                E.ground.μ.real good ∧
              ∀ ω ∈ good,
                ∀ (r : R),
                  ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
                    ‖MindFormal.ProjectedHistory.vectorNoise (E.supportHistory ω) (receiver r) (b r) t‖ ≤
                        √(∑ d : D, allowance r d ^ OfNat.ofNat 2) ∧
                      ‖MindFormal.ProjectedHistory.vector (E.supportHistory ω) (receiver r) (b r) t‖ ≤
                        MindFormal.doseRetention (MindFormal.ProjectedHistory.loss (E.supportHistory ω) (receiver r)) t *
                              ‖MindFormal.ProjectedHistory.vector (E.supportHistory ω) (receiver r) (b r) (OfNat.ofNat 0)‖ +
                            MindFormal.forcingBill (MindFormal.ProjectedHistory.loss (E.supportHistory ω) (receiver r))
                              (MindFormal.ProjectedHistory.vectorForcing (E.supportHistory ω) (receiver r) (b r)) t +
                          OfNat.ofNat 2 * √(∑ d : D, allowance r d ^ OfNat.ofNat 2) :=
  @MindFormal.ProjectedHistory.vector_allowance_event_own N n T Λ _inst _inst_1 D _inst_2 Ω J R _inst_3 _inst_4 _inst_5 E receiver b H hH allowance σ ha enclosure hm ε he hl

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced.  Named
parameters and hypotheses: `X`, `Q`, `r`, `f`. Existing source: selective_profile_preorder. -/
theorem result_24_19_abstract_reflexive
    {X : Type u_1} {Q : Type u_2} (r f : X → Q → ℝ) :
    have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : Q), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.selective_profile_preorder X Q r f

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced.  Named
parameters and hypotheses: `X`, `Q`, `r`, `f`. Existing source: selective_profile_preorder. -/
theorem result_24_19_abstract_transitive
    {X : Type u_1} {Q : Type u_2} (r f : X → Q → ℝ) :
    have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : Q), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.selective_profile_preorder X Q r f

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced.  Named
parameters and hypotheses: `X`, `Q`, `r`, `f`. Existing source: selective_profile_preorder. -/
theorem result_24_19_abstract_equal_profiles
    {X : Type u_1} {Q : Type u_2} (r f : X → Q → ℝ) :
    have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : Q), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.selective_profile_preorder X Q r f

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced.  Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `X`, `D`, `E`, `control`, `Q`, `bar`, `clearance`. Existing source:
Readiness.native_profile_preorder. -/
theorem result_24_19_native_reflexive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseProfile (E x) Q bar clearance q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseProfile (control x) Q bar clearance q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.native_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced.  Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `X`, `D`, `E`, `control`, `Q`, `bar`, `clearance`. Existing source:
Readiness.native_profile_preorder. -/
theorem result_24_19_native_transitive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseProfile (E x) Q bar clearance q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseProfile (control x) Q bar clearance q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.native_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced.  Named
parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `X`, `D`, `E`, `control`, `Q`, `bar`, `clearance`. Existing source:
Readiness.native_profile_preorder. -/
theorem result_24_19_native_equal_profiles
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseProfile (E x) Q bar clearance q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseProfile (control x) Q bar clearance q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.native_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced.
Preparation failures and actual evidence returns remain in these original unconditional
probabilities. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `X`, `D`, `E`, `control`, `Q`, `bar`, `clearance`, `τ`.
Existing source: Readiness.after_profile_preorder. -/
theorem result_24_19_preparation_reflexive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (τ : X → Ω → NNReal) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseAfterProfile (E x) Q bar clearance (τ x) q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseAfterProfile (control x) Q bar clearance (τ x) q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.after_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance τ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced.
Preparation failures and actual evidence returns remain in these original unconditional
probabilities. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `X`, `D`, `E`, `control`, `Q`, `bar`, `clearance`, `τ`.
Existing source: Readiness.after_profile_preorder. -/
theorem result_24_19_preparation_transitive
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (τ : X → Ω → NNReal) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseAfterProfile (E x) Q bar clearance (τ x) q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseAfterProfile (control x) Q bar clearance (τ x) q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.after_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance τ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced.
Preparation failures and actual evidence returns remain in these original unconditional
probabilities. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `X`, `D`, `E`, `control`, `Q`, `bar`, `clearance`, `τ`.
Existing source: Readiness.after_profile_preorder. -/
theorem result_24_19_preparation_equal_profiles
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J] {X : Type u_5}
      {D : Type u_6} (E control : X → D → MindFormal.StateExperiment Ω N n T Λ J)
      (Q : D → MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (τ : X → Ω → NNReal) :
    have r : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.responseAfterProfile (E x) Q bar clearance (τ x) q.1 q.2;
      have f : (x : X) → (q : D × NNReal) → ℝ := fun (x : X) (q : D × NNReal) =>
        MindFormal.Readiness.falseAfterProfile (control x) Q bar clearance (τ x) q.1 q.2;
      have rel : (x y : X) → Prop := fun (x y : X) => ∀ (q : D × NNReal), r x q ≤ r y q ∧ f y q ≤ f x q;
      (∀ (x : X), rel x x) ∧
        (∀ (x y z : X), rel x y → rel y z → rel x z) ∧ ∀ (x y : X), rel x y ∧ rel y x ↔ r x = r y ∧ f x = f y :=
  @MindFormal.Readiness.after_profile_preorder Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 X D E control Q bar clearance τ

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced. E: hxy
and hyx are exactly the entry's incomparable-pair condition in the compared domain. This
conditional theorem neither assumes nor constructs an incomparable pair of admitted native
preparations. Named parameters and hypotheses: `X`, `Q`, `r`, `f`, `x`, `y`, `hxy`, `hyx`.
Existing source: no_real_selective_representation. -/
theorem result_24_19_no_real_selective_representation
    {X : Type u_1} {Q : Type u_2} (r f : X → Q → ℝ) (x y : X)
      (hxy : ¬∀ (q : Q), r x q ≤ r y q ∧ f y q ≤ f x q) (hyx : ¬∀ (q : Q), r y q ≤ r x q ∧ f x q ≤ f y q) :
    ¬∃ (score : X → ℝ), ∀ (a b : X), (∀ (q : Q), r a q ≤ r b q ∧ f b q ≤ f a q) ↔ score a ≤ score b :=
  @MindFormal.no_real_selective_representation X Q r f x y hxy hyx

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced. P:
S,w,r,rPrime,i,j are the chosen finite paid coordinates and their values. E: the indices are
distinct and present, weights positive, other paid coordinates fixed, the second change negative
and the first weighted gain exceeds that loss. These are the entry's explicit algebraic tradeoff
conditions. Named parameters and hypotheses: `Q`, `S`, `w`, `r`, `r'`, `i`, `j`, `hi`, `hj`,
`hij`, `_hw`, `hfixed`, `hfall`, `hgain`. Existing source: finite_weighted_tradeoff. -/
theorem result_24_19_weighted_score
    {Q : Type u_1} (S : Finset Q) (w r r' : Q → ℝ) {i j : Q} (hi : i ∈ S)
      (hj : j ∈ S) (hij : i ≠ j) (_hw : ∀ a ∈ S, OfNat.ofNat 0 < w a) (hfixed : ∀ a ∈ S, a ≠ i → a ≠ j → r' a = r a)
      (hfall : r' j - r j < OfNat.ofNat 0) (hgain : -w j * (r' j - r j) < w i * (r' i - r i)) :
    ∑ a ∈ S, w a * r a < ∑ a ∈ S, w a * r' a ∧ r' j < r j ∧ ¬∀ a ∈ S, r a ≤ r' a :=
  @MindFormal.finite_weighted_tradeoff Q S w r r' i j hi hj hij _hw hfixed hfall hgain

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: r/f are arbitrary answer and false-interpretation profiles indexed by the
common probe/deadline domain. Native specializations use the original changed/control
StateExperiments, fixed calibrated finite instruments, ordinary floor and complete native
returns. E: the relation compares every declared coordinate, with response upward and false
interpretation downward; no prior over changes or arbitrary future action is introduced. E:
hi,hj,hij,hw,hfixed,hfall,hgain are the declared finite tradeoff conditions. The falling
coordinate prevents pointwise dominance; no native preparations realizing these changes are
manufactured. Named parameters and hypotheses: `Q`, `S`, `w`, `r`, `r'`, `i`, `j`, `hi`, `hj`,
`hij`, `_hw`, `hfixed`, `hfall`, `hgain`. Existing source: finite_weighted_tradeoff. -/
theorem result_24_19_weighted_fall
    {Q : Type u_1} (S : Finset Q) (w r r' : Q → ℝ) {i j : Q} (hi : i ∈ S)
      (hj : j ∈ S) (hij : i ≠ j) (_hw : ∀ a ∈ S, OfNat.ofNat 0 < w a) (hfixed : ∀ a ∈ S, a ≠ i → a ≠ j → r' a = r a)
      (hfall : r' j - r j < OfNat.ofNat 0) (hgain : -w j * (r' j - r j) < w i * (r' i - r i)) :
    ∑ a ∈ S, w a * r a < ∑ a ∈ S, w a * r' a ∧ r' j < r j ∧ ¬∀ a ∈ S, r a ≤ r' a :=
  @MindFormal.finite_weighted_tradeoff Q S w r r' i j hi hj hij _hw hfixed hfall hgain

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: the two original record measures, measurable battery reads and statistic
specify the measured instrument, possibly on different probability spaces. E: hlaw is exactly
equality of battery laws; hr,hrPrime,hs are measurability of the declared read/statistic. This
pushforward assertion concerns the battery and does not infer equality of untested readiness.
Named parameters and hypotheses: `Ω`, `Ω'`, `B`, `Z`, `_inst`, `_inst_1`, `_inst_2`, `_inst_3`,
`μ`, `ν`, `read`, `read'`, `hr`, `hr'`, `hlaw`, `statistic`, `hs`. Existing source:
battery_statistic_law. -/
theorem result_24_19_battery_statistic_law
    {Ω : Type u_1} {Ω' : Type u_2} {B : Type u_3} {Z : Type u_4}
      [_inst : MeasurableSpace Ω] [_inst_1 : MeasurableSpace Ω'] [_inst_2 : MeasurableSpace B] [_inst_3 : MeasurableSpace Z]
      (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure Ω') (read : Ω → B) (read' : Ω' → B) (hr : Measurable read)
      (hr' : Measurable read') (hlaw : MeasureTheory.Measure.map read μ = MeasureTheory.Measure.map read' ν)
      (statistic : B → Z) (hs : Measurable statistic) :
    MeasureTheory.Measure.map (statistic ∘ read) μ = MeasureTheory.Measure.map (statistic ∘ read') ν :=
  @MindFormal.battery_statistic_law Ω Ω' B Z _inst _inst_1 _inst_2 _inst_3 μ ν read read' hr hr' hlaw statistic hs

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, Q the fixed
calibrated triples, bar/clearance their thresholds and H or L the finite certificate horizon.
All native writers, focus, actions and actual returned evidence remain. E: outside bad, hT
bounds the actual moving target for every implication carrier, hN bounds its actual raw activity
innovation, hb is nonnegative, and hclear places the sharp numerical envelope strictly below bar
plus clearance throughout the interval. hbad bounds the unconditional exceptional probability.
For the post-onset statement hdeadline covers tau+H by L. Actual activity exclusion is a
conclusion, not a premise.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`, `L`, `τ`, `deadline`,
`hdeadline`, `bad`, `upper`, `b`, `hb`, `hT`, `hN`, `hclear`. Existing source:
Readiness.capture_events_subset. -/
theorem result_24_19_capture_answer_event
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (L : NNReal)
      (τ deadline : Ω → NNReal) (hdeadline : ∀ (ω : Ω), deadline ω ≤ L) (bad : Set Ω) (upper b : Fin N → ℝ)
      (hb : ∀ q ∈ Q, OfNat.ofNat 0 ≤ b q.2.1)
      (hT : ∀ ω ∉ bad, ∀ q ∈ Q, ∀ s ∈ Set.Icc (OfNat.ofNat 0) L.toReal, (E.supportHistory ω).target q.2.1 s ≤ upper q.2.1)
      (hN : ∀ ω ∉ bad, ∀ q ∈ Q, ∀ s ≤ L, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl q.2.1))| ≤ b q.2.1)
      (hclear :
        ∀ ω ∉ bad,
          ∀ q ∈ Q,
            ∀ t ∈ Set.Icc (OfNat.ofNat 0) L.toReal,
              upper q.2.1 +
                    ((E.supportHistory ω).x (OfNat.ofNat 0) q.2.1 - upper q.2.1) * Real.exp (-E.mind.activity.ν * t) +
                  OfNat.ofNat 2 * b q.2.1 <
                bar + clearance) :
    {ω : Ω | ω ∈ MindFormal.Readiness.answeredFrom E Q bar clearance τ (deadline ω)} ⊆ bad ∧
        {ω : Ω | ω ∈ MindFormal.Readiness.understoodFrom E Q bar clearance τ (deadline ω)} ⊆ bad :=
  @MindFormal.Readiness.capture_events_subset Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance L τ deadline hdeadline bad upper b hb hT hN hclear

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, Q the fixed
calibrated triples, bar/clearance their thresholds and H or L the finite certificate horizon.
All native writers, focus, actions and actual returned evidence remain. E: outside bad, hT
bounds the actual moving target for every implication carrier, hN bounds its actual raw activity
innovation, hb is nonnegative, and hclear places the sharp numerical envelope strictly below bar
plus clearance throughout the interval. hbad bounds the unconditional exceptional probability.
For the post-onset statement hdeadline covers tau+H by L. Actual activity exclusion is a
conclusion, not a premise.  Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`,
`J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`, `L`, `τ`, `deadline`,
`hdeadline`, `bad`, `upper`, `b`, `hb`, `hT`, `hN`, `hclear`. Existing source:
Readiness.capture_events_subset. -/
theorem result_24_19_capture_interpretation_event
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (L : NNReal)
      (τ deadline : Ω → NNReal) (hdeadline : ∀ (ω : Ω), deadline ω ≤ L) (bad : Set Ω) (upper b : Fin N → ℝ)
      (hb : ∀ q ∈ Q, OfNat.ofNat 0 ≤ b q.2.1)
      (hT : ∀ ω ∉ bad, ∀ q ∈ Q, ∀ s ∈ Set.Icc (OfNat.ofNat 0) L.toReal, (E.supportHistory ω).target q.2.1 s ≤ upper q.2.1)
      (hN : ∀ ω ∉ bad, ∀ q ∈ Q, ∀ s ≤ L, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl q.2.1))| ≤ b q.2.1)
      (hclear :
        ∀ ω ∉ bad,
          ∀ q ∈ Q,
            ∀ t ∈ Set.Icc (OfNat.ofNat 0) L.toReal,
              upper q.2.1 +
                    ((E.supportHistory ω).x (OfNat.ofNat 0) q.2.1 - upper q.2.1) * Real.exp (-E.mind.activity.ν * t) +
                  OfNat.ofNat 2 * b q.2.1 <
                bar + clearance) :
    {ω : Ω | ω ∈ MindFormal.Readiness.answeredFrom E Q bar clearance τ (deadline ω)} ⊆ bad ∧
        {ω : Ω | ω ∈ MindFormal.Readiness.understoodFrom E Q bar clearance τ (deadline ω)} ⊆ bad :=
  @MindFormal.Readiness.capture_events_subset Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance L τ deadline hdeadline bad upper b hb hT hN hclear

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, Q the fixed
calibrated triples, bar/clearance their thresholds and H or L the finite certificate horizon.
All native writers, focus, actions and actual returned evidence remain. E: outside bad, hT
bounds the actual moving target for every implication carrier, hN bounds its actual raw activity
innovation, hb is nonnegative, and hclear places the sharp numerical envelope strictly below bar
plus clearance throughout the interval. hbad bounds the unconditional exceptional probability.
For the post-onset statement hdeadline covers tau+H by L. Actual activity exclusion is a
conclusion, not a premise. Apply the theorem to the changed arm for its response coordinate.
Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`, `_inst_2`,
`_inst_3`, `E`, `Q`, `bar`, `clearance`, `H`, `bad`, `q`, `hbad`, `upper`, `b`, `hb`, `hT`,
`hN`, `hclear`. Existing source: Readiness.capture_chances. -/
theorem result_24_19_capture_answer_chance
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (H : NNReal)
      (bad : Set Ω) (q : ℝ) (hbad : E.ground.μ.real bad ≤ q) (upper b : Fin N → ℝ) (hb : ∀ c ∈ Q, OfNat.ofNat 0 ≤ b c.2.1)
      (hT : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal, (E.supportHistory ω).target c.2.1 s ≤ upper c.2.1)
      (hN : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ≤ H, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl c.2.1))| ≤ b c.2.1)
      (hclear :
        ∀ ω ∉ bad,
          ∀ c ∈ Q,
            ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
              upper c.2.1 +
                    ((E.supportHistory ω).x (OfNat.ofNat 0) c.2.1 - upper c.2.1) * Real.exp (-E.mind.activity.ν * t) +
                  OfNat.ofNat 2 * b c.2.1 <
                bar + clearance) :
    E.ground.μ.real (MindFormal.Readiness.answered E Q bar clearance H) ≤ q ∧
        E.ground.μ.real (MindFormal.Readiness.understood E Q bar clearance H) ≤ q :=
  @MindFormal.Readiness.capture_chances Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance H bad q hbad upper b hb hT hN hclear

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, Q the fixed
calibrated triples, bar/clearance their thresholds and H or L the finite certificate horizon.
All native writers, focus, actions and actual returned evidence remain. E: outside bad, hT
bounds the actual moving target for every implication carrier, hN bounds its actual raw activity
innovation, hb is nonnegative, and hclear places the sharp numerical envelope strictly below bar
plus clearance throughout the interval. hbad bounds the unconditional exceptional probability.
For the post-onset statement hdeadline covers tau+H by L. Actual activity exclusion is a
conclusion, not a premise. Apply the theorem to the control arm for its false-interpretation
coordinate. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`, `_inst_1`,
`_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`, `H`, `bad`, `q`, `hbad`, `upper`, `b`, `hb`,
`hT`, `hN`, `hclear`. Existing source: Readiness.capture_chances. -/
theorem result_24_19_capture_false_chance
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ) (H : NNReal)
      (bad : Set Ω) (q : ℝ) (hbad : E.ground.μ.real bad ≤ q) (upper b : Fin N → ℝ) (hb : ∀ c ∈ Q, OfNat.ofNat 0 ≤ b c.2.1)
      (hT : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ∈ Set.Icc (OfNat.ofNat 0) H.toReal, (E.supportHistory ω).target c.2.1 s ≤ upper c.2.1)
      (hN : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ≤ H, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl c.2.1))| ≤ b c.2.1)
      (hclear :
        ∀ ω ∉ bad,
          ∀ c ∈ Q,
            ∀ t ∈ Set.Icc (OfNat.ofNat 0) H.toReal,
              upper c.2.1 +
                    ((E.supportHistory ω).x (OfNat.ofNat 0) c.2.1 - upper c.2.1) * Real.exp (-E.mind.activity.ν * t) +
                  OfNat.ofNat 2 * b c.2.1 <
                bar + clearance) :
    E.ground.μ.real (MindFormal.Readiness.answered E Q bar clearance H) ≤ q ∧
        E.ground.μ.real (MindFormal.Readiness.understood E Q bar clearance H) ≤ q :=
  @MindFormal.Readiness.capture_chances Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance H bad q hbad upper b hb hT hN hclear

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, Q the fixed
calibrated triples, bar/clearance their thresholds and H or L the finite certificate horizon.
All native writers, focus, actions and actual returned evidence remain. E: outside bad, hT
bounds the actual moving target for every implication carrier, hN bounds its actual raw activity
innovation, hb is nonnegative, and hclear places the sharp numerical envelope strictly below bar
plus clearance throughout the interval. hbad bounds the unconditional exceptional probability.
For the post-onset statement hdeadline covers tau+H by L. Actual activity exclusion is a
conclusion, not a premise. The read is the original inclusive onset/deadline instrument;
preparation failures are retained. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`,
`Λ`, `J`, `_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`, `τ`, `H`, `L`,
`hdeadline`, `bad`, `q`, `hbad`, `upper`, `b`, `hb`, `hT`, `hN`, `hclear`. Existing source:
Readiness.capture_after_chances. -/
theorem result_24_19_capture_after_answer
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      (τ : Ω → NNReal) (H L : NNReal) (hdeadline : ∀ (ω : Ω), τ ω + H ≤ L) (bad : Set Ω) (q : ℝ)
      (hbad : E.ground.μ.real bad ≤ q) (upper b : Fin N → ℝ) (hb : ∀ c ∈ Q, OfNat.ofNat 0 ≤ b c.2.1)
      (hT : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ∈ Set.Icc (OfNat.ofNat 0) L.toReal, (E.supportHistory ω).target c.2.1 s ≤ upper c.2.1)
      (hN : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ≤ L, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl c.2.1))| ≤ b c.2.1)
      (hclear :
        ∀ ω ∉ bad,
          ∀ c ∈ Q,
            ∀ t ∈ Set.Icc (OfNat.ofNat 0) L.toReal,
              upper c.2.1 +
                    ((E.supportHistory ω).x (OfNat.ofNat 0) c.2.1 - upper c.2.1) * Real.exp (-E.mind.activity.ν * t) +
                  OfNat.ofNat 2 * b c.2.1 <
                bar + clearance) :
    E.ground.μ.real {ω : Ω | MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)} ≤ q ∧
        E.ground.μ.real
            {ω : Ω | MindFormal.Readiness.understandingTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)} ≤
          q :=
  @MindFormal.Readiness.capture_after_chances Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ H L hdeadline bad q hbad upper b hb hT hN hclear

end

section
attribute [local instance] Classical.propDecidable
/-- 24.19; ORDER L33. P: E is the original arbitrary own-noise StateExperiment, Q the fixed
calibrated triples, bar/clearance their thresholds and H or L the finite certificate horizon.
All native writers, focus, actions and actual returned evidence remain. E: outside bad, hT
bounds the actual moving target for every implication carrier, hN bounds its actual raw activity
innovation, hb is nonnegative, and hclear places the sharp numerical envelope strictly below bar
plus clearance throughout the interval. hbad bounds the unconditional exceptional probability.
For the post-onset statement hdeadline covers tau+H by L. Actual activity exclusion is a
conclusion, not a premise. The control retains the same declared onset convention and full
preparation history. Named parameters and hypotheses: `Ω`, `_inst`, `N`, `n`, `T`, `Λ`, `J`,
`_inst_1`, `_inst_2`, `_inst_3`, `E`, `Q`, `bar`, `clearance`, `τ`, `H`, `L`, `hdeadline`,
`bad`, `q`, `hbad`, `upper`, `b`, `hb`, `hT`, `hN`, `hclear`. Existing source:
Readiness.capture_after_chances. -/
theorem result_24_19_capture_after_false
    {Ω : Type u_1} [_inst : MeasurableSpace Ω] {N n : ℕ} {T : Type u_2}
      {Λ : Type u_3} {J : Type u_4} [_inst_1 : Fintype T] [_inst_2 : Fintype Λ] [_inst_3 : Fintype J]
      (E : MindFormal.StateExperiment Ω N n T Λ J) (Q : MindFormal.Readiness.Instrument N) (bar clearance : ℝ)
      (τ : Ω → NNReal) (H L : NNReal) (hdeadline : ∀ (ω : Ω), τ ω + H ≤ L) (bad : Set Ω) (q : ℝ)
      (hbad : E.ground.μ.real bad ≤ q) (upper b : Fin N → ℝ) (hb : ∀ c ∈ Q, OfNat.ofNat 0 ≤ b c.2.1)
      (hT : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ∈ Set.Icc (OfNat.ofNat 0) L.toReal, (E.supportHistory ω).target c.2.1 s ≤ upper c.2.1)
      (hN : ∀ ω ∉ bad, ∀ c ∈ Q, ∀ s ≤ L, |DFunLike.coe (E.supportHistory ω).driver s (Sum.inr (Sum.inl c.2.1))| ≤ b c.2.1)
      (hclear :
        ∀ ω ∉ bad,
          ∀ c ∈ Q,
            ∀ t ∈ Set.Icc (OfNat.ofNat 0) L.toReal,
              upper c.2.1 +
                    ((E.supportHistory ω).x (OfNat.ofNat 0) c.2.1 - upper c.2.1) * Real.exp (-E.mind.activity.ν * t) +
                  OfNat.ofNat 2 * b c.2.1 <
                bar + clearance) :
    E.ground.μ.real {ω : Ω | MindFormal.Readiness.answerTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)} ≤ q ∧
        E.ground.μ.real
            {ω : Ω | MindFormal.Readiness.understandingTimeFrom E Q bar clearance τ ω ≤ WithTop.some (τ ω + H)} ≤
          q :=
  @MindFormal.Readiness.capture_after_chances Ω _inst N n T Λ J _inst_1 _inst_2 _inst_3 E Q bar clearance τ H L hdeadline bad q hbad upper b hb hT hN hclear

end

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration Capture
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 24.16; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E, ω, t, p, b and a specify any own-noise experiment, history, time and value coordinate. E: ht is nonnegative time. Subtracting the actual value innovation from the endpoint change gives a positive systematic contribution exactly when the complete CA1 credit integral is positive. Every moving presence derivative and the whole vector forecast remain in assembledResidual. -/
@[clause "24.16" 34]
theorem result_24_16_systematic_endpoint (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t : ℝ) (ht : 0 ≤ t) (p : Fin N) (b : Fin n) (a : T) :
    0 < (E.supportHistory ω).v t p b a - (E.supportHistory ω).v 0 p b a -
      (E.supportHistory ω).driver t.toNNReal (.inr (.inr (.inl (p,b,a)))) ↔
      0 < creditIntegral E ω t p b a := by
  apply Capture.systematic_endpoint_iff
  all_goals assumption

/-- 24.16; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E, H, p, b, a, allowance and σ specify the native experiment, coordinate and stopped loading/innovation allowances. E: hH is the contained horizon and ha positive allowance. The probability that the same loading certificate and credit margin hold yet the endpoint fails to rise is at most projectedNoisePrice. The credit margin is tested on the bad event, not assumed as a law; the actual innovation is identified and priced on the same event. General state-dependent correlated noise is retained. -/
@[clause "24.16" 35]
theorem result_24_16_reliable_endpoint (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (p : Fin N) (b : Fin n) (a : T)
    {allowance σ : ℝ} (ha : 0 < allowance) :
    E.ground.μ.real {ω | E.LinearLoadingBound
      (coordinateWeight (.inr (.inr (.inl (p,b,a))))) H σ ω ∧
      allowance < creditIntegral E ω H p b a ∧
      (E.supportHistory ω).v H p b a ≤ (E.supportHistory ω).v 0 p b a} ≤
      projectedNoisePrice allowance σ H := by
  apply Capture.positive_endpoint_price
  all_goals assumption

/-- 24.16; ORDER L48. P: N, n, T, Λ, J, I, A, u, q, v and w specify an admitted instance and matched drive arguments. E: hu is nonnegative input, hq an eligible binary pulse, hm coordinatewise magnitude order. The actual admitted drive is weakly ordered, including its flat and saturated branches; no strict effect or score effect is inferred. -/
@[clause "24.16" 36]
theorem result_24_16_magnitude_drive {I : EquationInstance N n T Λ J} (A : InstanceAdmission I)
    (u q : ℝ) (hu : 0 ≤ u) (hq : q ∈ ({0,1} : Set ℝ))
    (v w : Fin n → T → ℝ) (hm : ∀ b t, |v b t| ≤ |w b t|) :
    I.drive u q v ≤ I.drive u q w := by
  apply Capture.magnitude_drive_order
  all_goals assumption

/-- 24.16; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E, ω, H and p specify the history and content. E: hstart is zero entering activity, hinput and hfocus absent external/focus inputs, hsupport nonpositive complete residual/relation support, and hnoise zero activity innovation for this deterministic comparison. D(0,0,v)=0 makes the full target zero; CA5 then keeps the content at zero throughout the window despite arbitrary changing values. This excludes deterministic self-start only. -/
@[clause "24.16" 38]
theorem result_24_16_no_value_self_start (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (H : ℝ≥0) (p : Fin N) (hstart : (E.supportHistory ω).x 0 p = 0)
    (hinput : ∀ s ∈ Icc (0 : ℝ) H, (E.supportHistory ω).input s p = 0)
    (hfocus : ∀ s ∈ Icc (0 : ℝ) H, (E.supportHistory ω).pulse s p = 0)
    (hsupport : ∀ s ∈ Icc (0 : ℝ) H,
      (E.supportHistory ω).residue s p +
        ∑ j, (E.supportHistory ω).W s p j * (E.supportHistory ω).x s j ≤ 0)
    (hnoise : ∀ s : ℝ≥0, s ≤ H →
      (E.supportHistory ω).driver s (.inr (.inl p)) = 0) :
    ∀ t ∈ Icc (0 : ℝ) H, (E.supportHistory ω).x t p = 0 := by
  apply Capture.no_value_self_start
  all_goals assumption

/-- 24.16; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E, ω, H, p, target and bar specify the separately named comparison. E: h_target holds the complete target and h_noise sets the activity innovation to zero only on this comparison. The exponential is exact, and both upward and downward log crossing tests follow under their displayed directional conditions. No noisy native waiting-time equality is inferred. -/
@[clause "24.16" 40]
theorem result_24_16_exact_crossing (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (H : ℝ≥0) (p : Fin N) (target bar : ℝ)
    (h_target : ∀ s ∈ Icc (0 : ℝ) H, (E.supportHistory ω).target p s = target)
    (h_noise : ∀ s : ℝ≥0, s ≤ H →
      (E.supportHistory ω).driver s (.inr (.inl p)) = 0) :
    (∀ t ∈ Icc (0 : ℝ) H, (E.supportHistory ω).x t p =
      referenceActivity E.mind.activity.ν target ((E.supportHistory ω).x 0 p) t) ∧
    ((E.supportHistory ω).x 0 p < bar → bar < target →
      ∀ t ∈ Icc (0 : ℝ) H,
        bar ≤ (E.supportHistory ω).x t p ↔
          passageTime E.mind.activity.ν target ((E.supportHistory ω).x 0 p) bar ≤ t) ∧
    (target < bar → bar < (E.supportHistory ω).x 0 p →
      ∀ t ∈ Icc (0 : ℝ) H,
        (E.supportHistory ω).x t p ≤ bar ↔
          Real.log (((E.supportHistory ω).x 0 p-target)/(bar-target)) /
            E.mind.activity.ν ≤ t) := by
  apply Capture.constant_target_exact
  all_goals assumption

/-- 24.16; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E, t, i and j specify an arbitrary own-noise relation coordinate. E: ht is positive time, h0 and hdrift the invariant occupation’s endpoint and joint drift integrability, hmean the clause’s expressly granted zero-mean innovation, hstationary the invariant coordinate law and hstationaryDrift its full drift law. The expectation of the complete gain-weighted II bracket vanishes with both writers and their covariance retained. No invariant occupation or convergence is constructed. -/
@[clause "24.16" 41]
theorem result_24_16_stationary_relations (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (ht : 0 < t) (i j : Fin N)
    (h0 : Integrable (fun ω ↦ (E.supportHistory ω).state 0 (.inl (i,j))) E.ground.μ)
    (hdrift : Integrable (fun p : Ω × ℝ ↦ assembledDrift (E.supportHistory p.1).data
      ((E.supportHistory p.1).input p.2) ((E.supportHistory p.1).pulse p.2)
      ((E.supportHistory p.1).state p.2) (.inl (i,j)))
      (E.ground.μ.prod (volume.restrict (Ioc 0 t))))
    (hmean : Judgment.OwnInnovationMeanZero E t (.inl (i,j)))
    (hstationary : IdentDistrib (fun ω ↦ (E.supportHistory ω).state t (.inl (i,j)))
      (fun ω ↦ (E.supportHistory ω).state 0 (.inl (i,j))) E.ground.μ E.ground.μ)
    (hstationaryDrift : ∀ s ∈ Ioc (0 : ℝ) t, IdentDistrib
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inl (i,j)))
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inl (i,j)))
      E.ground.μ E.ground.μ) :
    (∫ ω, currentGain (E.supportHistory ω).data ((E.supportHistory ω).input 0)
      ((E.supportHistory ω).state 0) *
      structuralBracket (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) i j ∂E.ground.μ) = 0 := by
  apply Capture.stationary_relation_balance
  all_goals assumption

/-- 24.16; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E, t, i, b and a specify any value kind and horizon. E: ht, h0, hdrift, hmean, hstationary and hstationaryDrift are the positive time, integrable invariant occupation and the expressly granted mean-zero innovation conditions. The complete III credit factor has expectation zero, with the moving whole-vector forecast retained. This is a necessary balance, without existence, uniqueness or settling. -/
@[clause "24.16" 42]
theorem result_24_16_stationary_values (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (ht : 0 < t) (i : Fin N) (b : Fin n) (a : T)
    (h0 : Integrable (fun ω ↦ (E.supportHistory ω).state 0
      (.inr (.inr (.inl (i,b,a))))) E.ground.μ)
    (hdrift : Integrable (fun p : Ω × ℝ ↦ assembledDrift (E.supportHistory p.1).data
      ((E.supportHistory p.1).input p.2) ((E.supportHistory p.1).pulse p.2)
      ((E.supportHistory p.1).state p.2) (.inr (.inr (.inl (i,b,a)))))
      (E.ground.μ.prod (volume.restrict (Ioc 0 t))))
    (hmean : Judgment.OwnInnovationMeanZero E t (.inr (.inr (.inl (i,b,a)))))
    (hstationary : IdentDistrib
      (fun ω ↦ (E.supportHistory ω).state t (.inr (.inr (.inl (i,b,a)))))
      (fun ω ↦ (E.supportHistory ω).state 0 (.inr (.inr (.inl (i,b,a))))) E.ground.μ E.ground.μ)
    (hstationaryDrift : ∀ s ∈ Ioc (0 : ℝ) t, IdentDistrib
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) (.inr (.inr (.inl (i,b,a)))))
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) (.inr (.inr (.inl (i,b,a)))))
      E.ground.μ E.ground.μ) :
    (∫ ω, (E.supportHistory ω).data.presence
      (mindTrace ((E.supportHistory ω).state 0) i) * (E.supportHistory ω).data.η b *
      (E.supportHistory ω).data.response (assembledResidual (E.supportHistory ω).data
        ((E.supportHistory ω).input 0) ((E.supportHistory ω).state 0) a) b ∂E.ground.μ) = 0 := by
  apply Capture.stationary_value_balance
  all_goals assumption

/-- 24.16; ORDER L48. P: none; both complete preparations and the rational instance are constructed from data. E: none. Raising the appetitive coordinate from zero to one leaves the instance’s actual qualified Y and O scores unchanged. Admission, unequal positive η, responding surprise gain and every required nonzero noise row are proved. The comparison is at the readout level of §2, without a held native trajectory or a no-act counterexample. -/
@[clause "24.16" 37]
theorem result_24_16_flat_appetitive_reads :
    let I := flatReadData.toInstance flatReadData_admissible 1
    InstanceAdmission I ∧
    0 < mindValue (flatReadState 1).val 0 0 () -
      mindValue (flatReadState 0).val 0 0 () ∧
    I.reads.attention (physicalReadState 0 (flatReadState 1)) =
      I.reads.attention (physicalReadState 0 (flatReadState 0)) ∧
    I.reads.output (physicalReadState 0 (flatReadState 1)) =
      I.reads.output (physicalReadState 0 (flatReadState 0)) ∧
    I.reads.awarenessBar < mindActivity (flatReadState 0).val 0 ∧
    I.reads.attentionBar < I.reads.attention (physicalReadState 0 (flatReadState 0)) ∧
    I.reads.actionBar < I.reads.output (physicalReadState 0 (flatReadState 0)) ∧
    I.η 0 ≠ I.η 1 ∧ I.gain 0 < I.gain (fun _ _ ↦ 1) := by
  apply Capture.appetitive_increment_flat_scores

/-- 24.16; ORDER L48. P: Ω, N, n, T, Λ, J and their measurable/finite instances, E, ω, H, p, k, t, b, a, allowance, d, lo, hi, bx, paidStat and aim specify the two complete native continuations in a declared causal comparison and the whole-record consequence instruments. E: hcredit and hinnovation are CA1’s complete credit/innovation margin; hb, hsupport and hxnoise are CA5’s full competing-support enclosure; hclock, hguard, hbefore, hmax and hpriority are CA2’s actual clock/qualification/earlier-exclusion/rival/priority tests for both continuations; calibration specifies the paid-statistic and aim ordering for those whole records, including the declared horizon and costs. The value increase, complete competing activity envelope, both native marks and the conflicting paid/aim record comparison are all derived. No native act or aim difference on the actual runs is supplied, and no matched-state derivative orders two later histories. This entry-only partial certificate joins credit, an unidentified generic envelope and native marks without proving their substantive route link or the aim route loss. -/
@[clause "24.16"]
theorem result_24_16_credit_route_aim
    (E : Fin 2 → StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0)
    (p : Fin 2 → Fin N) (k : Fin 2 → ℕ) (t : Fin 2 → ℝ)
    (b : Fin n) (a : T) (allowance : ℝ)
    (hcredit : allowance < creditIntegral (E 0) ω H (p 0) b a)
    (hinnovation : |((E 0).supportHistory ω).driver H
      (.inr (.inr (.inl (p 0, b, a))))| ≤ allowance)
    (d : Fin N) (lo hi bx : ℝ) (hb : 0 ≤ bx)
    (hsupport : ∀ s ∈ Icc (0 : ℝ) H,
      lo ≤ ((E 0).supportHistory ω).target d s ∧
        ((E 0).supportHistory ω).target d s ≤ hi)
    (hxnoise : ∀ s : ℝ≥0, s ≤ H →
      |((E 0).supportHistory ω).driver s (.inr (.inl d))| ≤ bx)
    (hclock : ∀ q,
      (((E q).supportHistory ω).native H false).release (k q) ≤ t q ∧ t q ≤ H)
    (hguard : ∀ q, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) (p q))
    (hbefore : ∀ q s,
      (((E q).supportHistory ω).native H false).release (k q) ≤ s → s < t q →
        ∀ j, ((E q).supportHistory ω).reads.guards false
          (((E q).supportHistory ω).realPath s) j < 0)
    (hmax : ∀ q j, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) j →
        ((E q).supportHistory ω).reads.scores false
          (((E q).supportHistory ω).realPath (t q)) j ≤
        ((E q).supportHistory ω).reads.scores false
          (((E q).supportHistory ω).realPath (t q)) (p q))
    (hpriority : ∀ q j, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) j →
        ((E q).supportHistory ω).reads.scores false
          (((E q).supportHistory ω).realPath (t q)) j =
        ((E q).supportHistory ω).reads.scores false
          (((E q).supportHistory ω).realPath (t q)) (p q) → p q ≤ j)
    (paidStat aim : PhysicalGlobalData N n T Λ → ℝ)
    (calibration : ∀ ω',
      (E 0).supportRecord H false (k 0) ω' = (t 0, Sum.inl (p 0)) →
      (E 1).supportRecord H false (k 1) ω' = (t 1, Sum.inl (p 1)) →
        paidStat ((E 1).supportHistory ω') < paidStat ((E 0).supportHistory ω') ∧
        aim ((E 0).supportHistory ω') < aim ((E 1).supportHistory ω')) :
    ((E 0).supportHistory ω).v 0 (p 0) b a <
      ((E 0).supportHistory ω).v H (p 0) b a ∧
    (∀ s ∈ Icc (0 : ℝ) H,
      lo + (((E 0).supportHistory ω).x 0 d - lo) *
        Real.exp (-(E 0).mind.activity.ν * s) - 2 * bx ≤
          ((E 0).supportHistory ω).x s d ∧
      ((E 0).supportHistory ω).x s d ≤
        hi + (((E 0).supportHistory ω).x 0 d - hi) *
          Real.exp (-(E 0).mind.activity.ν * s) + 2 * bx) ∧
    (∀ q, (E q).supportRecord H false (k q) ω = (t q, Sum.inl (p q))) ∧
    (let rp := (E 0).supportHistory ω
     let rc := (E 1).supportHistory ω
     paidStat rc < paidStat rp ∧ aim rp < aim rc) := by
  apply Capture.credit_route_marks_aim
  all_goals assumption

end
end MindFormal


/-! ORDER L49: the active payment counterexamples. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory PaymentMind
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- 24.16.32; ORDER L49. P: Ω and its measurable structure, G specify the common
Brownian ground; e is the constant loading size. E: he gives strictly positive
loading, hG is the existing constructor's completed-ground condition. All
admission fields, linear presence, identity response, zero residue, changing
gain, bounded return to every act, strict qualified native winners, positive
primary delivery and active II are derived. The overforecast has zero presence
rate, forecast two, delivery one and III drift minus one. A constructed bounded
stop preserves the negative drift, and a joint source tube contains a
positive-probability residence event. No monotone Brownian path is asserted. -/
@[clause "24.16" 32]
theorem result_24_16_positive_payment_negative_write
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    (∀ (p v : ℝ) (hp : 0 < p),
      InstanceAdmission (mind e) ∧
    (mind e).gain (fun _ _ ↦ 0) < (mind e).gain (fun _ _ ↦ 1) ∧
    (∀ i, 0 < (mind e).presence (mindTrace (state p v) i)) ∧
    (∀ c, 0 < (mind e).reads.guards c (physicalState p v hp.le) 0 ∧
      (mind e).reads.scores c (physicalState p v hp.le) 1 <
        (mind e).reads.scores c (physicalState p v hp.le) 0) ∧
    (∀ ω (H : ℝ≥0) c,
      ((((experiment he p v hp.le G hG).supportHistory ω).native H c).search 0).event =
      some (0, 0)) ∧
    (∀ᵐ ω ∂G.μ, (∀ t, ((experiment he p v hp.le G hG).supportHistory ω).input t 1 = 1) ∧
      0 < assembledDrift ((experiment he p v hp.le G hG).supportHistory ω).data
        (((experiment he p v hp.le G hG).supportHistory ω).input 0)
        (((experiment he p v hp.le G hG).supportHistory ω).pulse 0)
        (((experiment he p v hp.le G hG).supportHistory ω).state 0) (.inl (0, 0)))) ∧
    ((mind e).gain (fun _ _ ↦ 0) = 1 ∧
    (mind e).gain (fun _ _ ↦ 1) = 2 ∧
    (∀ r, (mind e).presence r = r ()) ∧
    (∀ z b, (mind e).response z b = z b) ∧
    (∀ r, (mind e).residue r = 0) ∧
    (∀ u b, (mind e).drift.reward u b = u 1)) ∧
    (∀ t h, 0 ≤ returned t h ∧ ‖returned t h‖ ≤ 1 ∧ returned t h 1 = 1 ∧
      returned t h 0 ≤ 1 / 50) ∧
    (∀ (h : FiniteActionHistory (Fin 2)) (k : ℕ) (a t : ℝ) (i : Fin 2),
      h.val k = (a, Sum.inl i) → a < t → t < a + 1 →
      1 / 100 ≤ returned t (actionPast t h) 0) ∧
    (assembledPresenceRate (mind e).drift (state 1 2) 0 = 0 ∧
    assembledPresenceRate (mind e).drift (state 1 2) 1 = 0 ∧
    (mind e).drift.reward input 0 = 1 ∧
    (∑ i, (mind e).presence (mindTrace (state 1 2) i) * mindValue (state 1 2) i 0 ()) = 2 ∧
    assembledDrift (mind e).drift input focus (state 1 2) (.inr (.inr (.inl (0, 0, ())))) = -1 ∧
    assembledDrift (mind e).drift input focus (state 1 2) (.inl (0, 0)) = 2) ∧
    (∃ r : ℝ≥0, ∃ τ : Ω → ℝ≥0, ∃ δ : ℝ,
      0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧
      IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
      (∀ ω, 0 < τ ω ∧ τ ω ≤ 1) ∧
      (∀ ω t, t ≤ τ ω → ‖ownState he 1 2 (by norm_num) G hG t ω - state 1 2‖ ≤ r) ∧
      (∀ ω, (experiment he 1 2 (by norm_num) G hG).own.data.toPhysicalNoiseData.Good ω →
        ∀ t : ℝ≥0, t ≤ τ ω →
          assembledDrift ((experiment he 1 2 (by norm_num) G hG).supportHistory ω).data
            (((experiment he 1 2 (by norm_num) G hG).supportHistory ω).input t)
            (((experiment he 1 2 (by norm_num) G hG).supportHistory ω).pulse t)
            (((experiment he 1 2 (by norm_num) G hG).supportHistory ω).state t)
              (.inr (.inr (.inl (0, 0, ())))) < 0) ∧
      0 < G.μ {ω | (experiment he 1 2 (by norm_num) G hG).own.data.toPhysicalNoiseData.Good ω ∧
        (∀ j t, t ≤ 1 → |G.brownian j t ω| < 1) ∧ δ < (τ ω : ℝ)}) := by
  exact ⟨fun p v hp ↦ prepared_active he p v hp G hG, mechanisms e,
    returned_bounds, returns_every_act, overforecast e, overforecast_stopped he G hG⟩

/-- 24.16.33; ORDER L49. P: Ω, its measurable structure, G and e. E: he and hG
as above. The same active admitted instance and act-responsive world have two
complete native preparations with identical activities, clock data and zero
entering values, but proxy traces one and two. Primary deliveries are one on
both runs. A common bounded positive stopping time, the two right mean
derivatives one and two, and different stopped mean curves are conclusions.
All initial native marks and all activity, gain and return properties are
derived from the prepared data, not supplied as a protocol. -/
@[clause "24.16" 33]
theorem result_24_16_payment_does_not_determine_mean
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    let E₁ := experiment he 1 0 (by norm_num) G hG
    let E₂ := experiment he 2 0 (by norm_num) G hG
    let τ := pairStop he G hG
    let m₁ := fun t : ℝ ↦ ∫ ω, mindValue ((E₁.supportHistory ω).state (min t (τ ω : ℝ)))
      0 0 () ∂G.μ
    let m₂ := fun t : ℝ ↦ ∫ ω, mindValue ((E₂.supportHistory ω).state (min t (τ ω : ℝ)))
      0 0 () ∂G.μ
    (∀ (p v : ℝ) (hp : 0 < p),
      InstanceAdmission (mind e) ∧
    (mind e).gain (fun _ _ ↦ 0) < (mind e).gain (fun _ _ ↦ 1) ∧
    (∀ i, 0 < (mind e).presence (mindTrace (state p v) i)) ∧
    (∀ c, 0 < (mind e).reads.guards c (physicalState p v hp.le) 0 ∧
      (mind e).reads.scores c (physicalState p v hp.le) 1 <
        (mind e).reads.scores c (physicalState p v hp.le) 0) ∧
    (∀ ω (H : ℝ≥0) c,
      ((((experiment he p v hp.le G hG).supportHistory ω).native H c).search 0).event =
      some (0, 0)) ∧
    (∀ᵐ ω ∂G.μ, (∀ t, ((experiment he p v hp.le G hG).supportHistory ω).input t 1 = 1) ∧
      0 < assembledDrift ((experiment he p v hp.le G hG).supportHistory ω).data
        (((experiment he p v hp.le G hG).supportHistory ω).input 0)
        (((experiment he p v hp.le G hG).supportHistory ω).pulse 0)
        (((experiment he p v hp.le G hG).supportHistory ω).state 0) (.inl (0, 0)))) ∧
    ((mind e).gain (fun _ _ ↦ 0) = 1 ∧
    (mind e).gain (fun _ _ ↦ 1) = 2 ∧
    (∀ r, (mind e).presence r = r ()) ∧
    (∀ z b, (mind e).response z b = z b) ∧
    (∀ r, (mind e).residue r = 0) ∧
    (∀ u b, (mind e).drift.reward u b = u 1)) ∧
    (∀ t h, 0 ≤ returned t h ∧ ‖returned t h‖ ≤ 1 ∧ returned t h 1 = 1 ∧
      returned t h 0 ≤ 1 / 50) ∧
    (∀ (h : FiniteActionHistory (Fin 2)) (k : ℕ) (a t : ℝ) (i : Fin 2),
      h.val k = (a, Sum.inl i) → a < t → t < a + 1 →
      1 / 100 ≤ returned t (actionPast t h) 0) ∧
    E₁.mind = E₂.mind ∧ E₁.world.world = E₂.world.world ∧
    (∀ c, E₁.mind.pause c = 1 ∧ E₂.mind.pause c = 1) ∧
    mindActivity (state 1 0) = mindActivity (state 2 0) ∧
    mindValue (state 1 0) = 0 ∧ mindValue (state 2 0) = 0 ∧
    mindTrace (state 1 0) 0 () = 1 ∧ mindTrace (state 2 0) 0 () = 2 ∧
    (∀ ω, (E₁.supportHistory ω).state 0 = state 1 0 ∧
      (E₂.supportHistory ω).state 0 = state 2 0) ∧
    IsStoppingTime G.filtration (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧
    (∀ ω, 0 < τ ω ∧ τ ω ≤ 1) ∧
    (∀ ω t, t ≤ τ ω → ‖ownState he 1 0 (by norm_num) G hG t ω‖ ≤ 4 ∧
      ‖ownState he 2 0 (by norm_num) G hG t ω‖ ≤ 4) ∧
    HasDerivWithinAt m₁ 1 (Ici 0) 0 ∧ HasDerivWithinAt m₂ 2 (Ici 0) 0 ∧ m₁ ≠ m₂ := by
  dsimp only
  refine ⟨fun p v hp ↦ prepared_active he p v hp G hG, mechanisms e,
    returned_bounds, returns_every_act, rfl, rfl,
    (fun c ↦ by norm_num [experiment, mind, RationalMind.toInstance, data]), rfl, ?_, ?_,
    rfl, rfl, fun ω ↦ ⟨own_start he 1 0 (by norm_num) G hG ω,
      own_start he 2 0 (by norm_num) G hG ω⟩, pairStop_stopping he G hG,
    pairStop_bounds he G hG, ?_, pair_mean_slope he G hG 1 (Or.inl rfl) (by norm_num),
    pair_mean_slope he G hG 2 (Or.inr rfl) (by norm_num), pair_means_differ he G hG⟩
  · funext i b a
    fin_cases i <;> norm_num [mindValue, state]
  · funext i b a
    fin_cases i <;> norm_num [mindValue, state]
  · intro ω t ht
    exact ⟨pairStop_state_bound he G hG ω 1 (Or.inl rfl) (by norm_num) ht,
      pairStop_state_bound he G hG ω 2 (Or.inr rfl) (by norm_num) ht⟩

end
end MindFormal

namespace MindFormal
noncomputable section
open Set MeasureTheory
open Capture
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000 in
-- Elaborate the full raw application family and its probability integrals.
/-- 24.16: credit raises actual value and reaches the actual output through the verified affine
lower response route; the identified opposing aim route is excluded by its full
support/innovation/window envelope. Native paid/control marks and the separately calibrated
whole-record order follow, with all Parts continuing.
P: Ω, l55_inst1, N, n, T, Λ, J, l55_inst4,
l55_inst5, l55_inst6, E, ω, H, p, k, t, b, a, allowance, baseline, rate, lo, hi, bx, L, U,
weight, offset, paidStat, aim.
E: ht, hrate, hbase, hcredit, hinnovation, route, paidOutput, hb,
hweight, hL, hU, hwindow, support, noise, aimRead, lossMargin, clock, controlGuard, before,
maximal, priority, calibration.
All implicit type/measure/finiteness instances are P. Inner
local read moduli, reference envelope/margin, template-tail comparison and preparation-law
identification conditions are E; their queried observables, windows, labels and laws are P. No
U. -/
@[clause "24.16" 39]
theorem result_24_16_credited_aim_loss_L55
    {Ω : Type*}
    [l55_inst1 : MeasurableSpace Ω]
    {N n : ℕ}
    {T Λ J : Type*}
    [l55_inst4 : Fintype T]
    [l55_inst5 : Fintype Λ]
    [l55_inst6 : Fintype J]
    (E : Fin 2 → StateExperiment Ω N n T Λ J)
    (ω : Ω)
    (H : ℝ≥0)
    (p : Fin 2 → Fin N)
    (k : Fin 2 → ℕ)
    (t : Fin 2 → ℝ)
    (ht : ∀ q, t q ∈ Icc (0 : ℝ) H)
    (b : Fin n)
    (a : T)
    (allowance baseline rate : ℝ)
    (hrate : 0 < rate)
    (hbase : baseline ≤ (E 0).mind.reads.actionBar)
    (hcredit : allowance+((E 0).mind.reads.actionBar-baseline)/rate <
      creditIntegral (E 0) ω (t 0) (p 0) b a)
    (hinnovation : |((E 0).supportHistory ω).driver (t 0).toNNReal
      (.inr (.inr (.inl (p 0,b,a))))| ≤ allowance)
    (route : ∀ z ∈ Icc (((E 0).supportHistory ω).v 0 (p 0) b a)
      (((E 0).supportHistory ω).v 0 (p 0) b a+
        creditIntegral (E 0) ω (t 0) (p 0) b a+allowance),
      baseline+rate*(z-((E 0).supportHistory ω).v 0 (p 0) b a) ≤
      (E 0).mind.reads.output
        ⟨(((E 0).supportHistory ω).x (t 0) (p 0),fun b' a' ↦
          if b'=b ∧ a'=a then z else ((E 0).supportHistory ω).v (t 0) (p 0) b' a'),
          (((E 0).supportHistory ω).realPath (t 0)).property.1 (p 0)⟩)
    (paidOutput : (E 0).mind.reads.outputs (p 0)=true)
    (lo hi bx L U weight offset : ℝ)
    (hb : 0 ≤ bx)
    (hweight : 0 ≤ weight)
    (hL : 0 ≤ L)
    (hU : U ≤ H)
    (hwindow : t 0 ∈ Icc L U)
    (support : ∀ s ∈ Icc (0 : ℝ) H,
      lo ≤ ((E 0).supportHistory ω).target (p 1) s ∧
        ((E 0).supportHistory ω).target (p 1) s ≤ hi)
    (noise : ∀ s : ℝ≥0, s ≤ H →
      |((E 0).supportHistory ω).driver s (.inr (.inl (p 1)))| ≤ bx)
    (aimRead : ∀ s ∈ Icc L U,
      (E 0).mind.reads.output (physicalReadState (p 1) (((E 0).supportHistory ω).realPath s)) ≤
        weight*((E 0).supportHistory ω).x s (p 1)+offset)
    (lossMargin : ∀ s ∈ Icc L U,
      weight*(hi+(((E 0).supportHistory ω).x 0 (p 1)-hi)*
        Real.exp (-(E 0).mind.activity.ν*s)+2*bx)+offset < (E 0).mind.reads.actionBar)
    (clock : ∀ q, (((E q).supportHistory ω).native H false).release (k q) ≤ t q)
    (controlGuard : 0 ≤ ((E 1).supportHistory ω).reads.guards false
      (((E 1).supportHistory ω).realPath (t 1)) (p 1))
    (before : ∀ q s, (((E q).supportHistory ω).native H false).release (k q) ≤ s → s < t q →
      ∀ j, ((E q).supportHistory ω).reads.guards false (((E q).supportHistory ω).realPath s) j < 0)
    (maximal : ∀ q j, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) j →
      ((E q).supportHistory ω).reads.scores false (((E q).supportHistory ω).realPath (t q)) j ≤
        ((E q).supportHistory ω).reads.scores false (((E q).supportHistory ω).realPath (t q)) (p q))
    (priority : ∀ q j, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) j →
      ((E q).supportHistory ω).reads.scores false (((E q).supportHistory ω).realPath (t q)) j =
        ((E q).supportHistory ω).reads.scores false (((E q).supportHistory ω).realPath (t q)) (p q) → p q ≤ j)
    (paidStat aim : PhysicalGlobalData N n T Λ → ℝ)
    (calibration : ∀ ω',
      (E 0).supportRecord H false (k 0) ω'=(t 0,Sum.inl (p 0)) →
      (E 1).supportRecord H false (k 1) ω'=(t 1,Sum.inl (p 1)) →
      paidStat ((E 1).supportHistory ω') < paidStat ((E 0).supportHistory ω') ∧
      aim ((E 0).supportHistory ω') < aim ((E 1).supportHistory ω')) :
    ((E 0).supportHistory ω).v 0 (p 0) b a < ((E 0).supportHistory ω).v (t 0) (p 0) b a ∧
    baseline+rate*(((E 0).supportHistory ω).v (t 0) (p 0) b a-
      ((E 0).supportHistory ω).v 0 (p 0) b a) ≤
      (E 0).mind.reads.output (physicalReadState (p 0) (((E 0).supportHistory ω).realPath (t 0))) ∧
    (∀ s ∈ Icc L U,
      (E 0).mind.reads.output (physicalReadState (p 1) (((E 0).supportHistory ω).realPath s)) <
        (E 0).mind.reads.actionBar ∧
      ((E 0).supportHistory ω).reads.guards false (((E 0).supportHistory ω).realPath s) (p 1) < 0) ∧
    ((E 0).supportHistory ω).reads.guards false
      (((E 0).supportHistory ω).realPath (t 0)) (p 1) < 0 ∧ p 0 ≠ p 1 ∧
    (∀ q, (E q).supportRecord H false (k q) ω=(t q,Sum.inl (p q))) ∧
    paidStat ((E 1).supportHistory ω) < paidStat ((E 0).supportHistory ω) ∧
    aim ((E 0).supportHistory ω) < aim ((E 1).supportHistory ω) :=
  @MindFormal.Capture.credited_read_aim_loss Ω l55_inst1 N n T Λ J l55_inst4 l55_inst5 l55_inst6 E ω H p k t ht b a allowance baseline rate hrate hbase hcredit hinnovation route paidOutput lo hi bx L U weight offset hb hweight hL hU hwindow support noise aimRead lossMargin clock controlGuard before maximal priority paidStat aim calibration

end
end MindFormal


namespace MindFormal
noncomputable section
open Set MeasureTheory OmissionTests
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 04.18 clause 2, D1-D3 and Boundary; ORDER L63. P: the original StateExperiment, finite state/noise
indices and measurable probability space, selected receiver/cue, horizon and declared coefficient
budgets. E: the verified full reference and complete drift/loading enclosures with strict
clearance (04.17a C7), D1's unreturned receiver and full loss/forcing bounds, the full neutral-
write bound, and the positive-denominator strict duration cutoff. The actual own-noise event, D2
bound, later link below wtest and strict loss from its start are conclusions. No value bank,
relation writer, native focus or innovation is frozen. No witness of simultaneous feasibility is
asserted here; 04.18.5 remains open. Every binder's P/E classification and exact source span is in
L63.md; U: none.
Named binders: `E`, `H`, `hH`, `refData`, `R`, `stream`, `allowance`, `loading`,
`mismatch`, `d0`, `L`, `delta`, `clearance`, `failure`, `hallow`, `hstream`, `hmass`, `hstart`,
`hd0`, `hL`, `hdelta`, `hmismatch`, `hbudget`, `hdrift`, `hloading`, `hclearance`, `r`, `c`, `h`,
`tread`, `a`, `f`, `w0`, `wtest`, `B`, `ha`, `hf`, `hw0`, `hinit`, `hread`, `hreadH`, `htest`,
`hden`, `hdenlt`, `hcut`, `hcoeff`, `hrest`. -/
@[clause "04.18" 2]
theorem result_04_18_weakening_l63 (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH : H ≤ E.horizon) {refData : MindDriftData (Fin N) n T Λ}
    (R : Ω → LearningReference refData H) (stream : Set Ω)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance failure : ℝ}
    (hallow : ∀ j, 0 < allowance j) (hstream : MeasurableSet stream)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (hstart : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (hd0 : 0 ≤ d0) (hL : 0 ≤ L) (hdelta : 0 ≤ delta)
    (hmismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (hbudget : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      (∫ z in (0:ℝ)..(t:ℝ), mismatch ω z) ≤ delta)
    (hdrift : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (hloading : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ j,
      ∑ k, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) j k)^2 ≤ loading j^2)
    (hclearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (r c : Fin N) {h tread a f w0 wtest B : ℝ}
    (ha : 0 < a) (hf : 0 ≤ f) (hw0 : 0 ≤ w0)
    (hinit : ∀ ω ∈ stream, mindRelation (E.start.state ω).val r c = w0)
    (hread : h ≤ tread) (hreadH : tread ≤ H) (htest : wtest < w0)
    (hden : 0 < wtest-f/a-2*allowance (.inl (r,c))-
      ((tread-h)*B+2*allowance (.inl (r,c))))
    (hdenlt : wtest-f/a-2*allowance (.inl (r,c))-
      ((tread-h)*B+2*allowance (.inl (r,c))) < w0-f/a)
    (hcut : Real.log ((w0-f/a)/(wtest-f/a-2*allowance (.inl (r,c))-
      ((tread-h)*B+2*allowance (.inl (r,c)))))/a < h)
    (hcoeff : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), (t:ℝ) ≤ h →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      let gain := E.mind.gain (fun k b ↦ |assembledResidual E.mind.drift
        ((E.supportHistory ω).input t) s k b|)
      let p := E.mind.presence (mindTrace s c)
      let e := E.mind.drive ((E.supportHistory ω).input t r)
        ((E.supportHistory ω).pulse t r) (mindValue s r)
      e = 0 ∧ a ≤ writerLoss E.mind.β gain p (mindActivity s c) (mindActivity s r) ∧
        writerForcing E.mind.β gain p e
          (∑ j ∈ Finset.univ.erase c, mindRelation s r j*mindActivity s j)
          (mindActivity s r) ≤ f)
    (hrest : ∀ ω ∈ stream, ∀ t : HorizonTime (H:ℝ), h ≤ (t:ℝ) → (t:ℝ) ≤ tread →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s (.inl (r,c))| ≤ B) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ j ∈ Finset.univ.filter (fun j ↦ loading j ≠ 0),
        2*Real.exp (-(allowance j^2/(2*loading j^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ u ∈ Icc 0 h, (E.supportHistory ω).e u r = 0) ∧
        (E.supportHistory ω).W h r c ≤ w0*Real.exp (-a*h)+
          f/a*(1-Real.exp (-a*h))+2*allowance (.inl (r,c)) ∧
        (E.supportHistory ω).W tread r c < wtest ∧
        (E.supportHistory ω).W tread r c < (E.supportHistory ω).W 0 r c ∧
        (∀ t : ℝ≥0, t ≤ H → ∀ j, |(E.supportHistory ω).driver t j| < allowance j) := by
  exact omission_weakening_event (E := E) (H := H) (hH := hH) (refData := refData) (R := R) (stream := stream) (allowance := allowance) (loading := loading) (mismatch := mismatch) (d0 := d0) (L := L) (delta := delta) (clearance := clearance) (failure := failure) (hallow := hallow) (hstream := hstream) (hmass := hmass) (hstart := hstart) (hd0 := hd0) (hL := hL) (hdelta := hdelta) (hmismatch := hmismatch) (hbudget := hbudget) (hdrift := hdrift) (hloading := hloading) (hclearance := hclearance) (r := r) (c := c) (h := h) (tread := tread) (a := a) (f := f) (w0 := w0) (wtest := wtest) (B := B) (ha := ha) (hf := hf) (hw0 := hw0) (hinit := hinit) (hread := hread) (hreadH := hreadH) (htest := htest) (hden := hden) (hdenlt := hdenlt) (hcut := hcut) (hcoeff := hcoeff) (hrest := hrest)

/-- 04.18 clauses 1, 3 and 4, D1-D5, carried neutral interval and 04.17a C3-C7; ORDER L63. P: one
original StateExperiment, a second existing ConstructedWorld on its identical mind and ground,
identical start, finite contents/noises, correct/wrong/cue/alternative labels and the declared
finite horizons. E: the verified full references, complete uniform coefficient/loading enclosures
and strict corridor clearance; D1's loss/forcing and zero receiver drive; integrable full II write
bills and D3 strict paid separation; complete common-pool and moving-value read bounds, reference
start margins, carried neutral target/start/tail caps, all-output early/rival exclusions and
crossing deadlines; the primitive paired world law on every common chronological history; the
summed innovation price at most epsilon below one half. The event, both original native FIRST
records, retained alternative, strict learned separation, residual activity difference, absent
returned correct label, and probability gap at least 1-2 epsilon greater than zero are proved.
Returned inputs keep their respective actual histories after acts. This is the source's
conditional certificate assertion, not a construction satisfying all certificates: 04.18.5 remains
open. L63.md classifies every binder and inherited field, with source spans. U: none.
Named
binders: `E`, `continued`, `correct`, `wrong`, `cue`, `alternative`, `H`, `hH`, `R`, `stream`,
`allowance`, `loading`, `mismatch`, `d0`, `L`, `delta`, `clearance`, `failure`, `hallow`,
`hstream`, `hmass`, `hstart`, `hd0`, `hL`, `hdelta`, `hmismatch`, `hbudget`, `hdrift`, `hloading`,
`hclearance`, `hne`, `h`, `p`, `U`, `a`, `f`, `w0`, `v0`, `Fcorrect`, `Falt`, `lowerLink`,
`upperLink`, `hh`, `hhp`, `hpU`, `hUH`, `ha`, `hf`, `hw0`, `hFc`, `hFa`, `hFci`, `hFai`, `hinit`,
`hweakening`, `hcorrectWrites`, `haltWrites`, `hlo`, `hhi`, `hpaidLower`, `hpaidUpper`,
`hseparation`, `cueLower`, `cueUpper`, `restLower`, `restUpper`, `loadLower`, `loadUpper`,
`lower`, `start`, `upper`, `startUpper`, `valueBill`, `hcueLower`, `hloadLower`,
`hreadCoefficients`, `hreadLower`, `hreadUpper`, `hotherOutputs`, `hvalue`, `hreadStart`,
`restBegin`, `restEnd`, `residual`, `restStart`, `restTarget`, `hr0`, `hrr`, `hrp`, `hrestStart`,
`hquiet`, `htail`, `hearly`, `hout`, `hstartBelow`, `hgap`, `hdeadline`, `hexclude`, `hknown`,
`ε`, `hprice`, `hε`. -/
@[clause "04.18" 1 3 4]
theorem result_04_18_paired_l63 (E : StateExperiment Ω N n T Λ J)
    (continued : ConstructedWorld E.mind E.ground)
    (correct wrong cue alternative : Fin N)
(H : ℝ≥0)
    (hH : H ≤ E.horizon)
    (R : Bool → Ω → LearningReference E.mind.drift H)
    (stream : Bool → Set Ω)
    (allowance loading : Bool → CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Bool → Ω → ℝ → ℝ)
    {d0 L delta clearance failure : Bool → ℝ}
    (hallow : ∀ b : Bool, ∀ j, 0 < (allowance b) j)
    (hstream : ∀ b : Bool, MeasurableSet (stream b))
    (hmass : ∀ b : Bool, 1-(failure b) ≤ (omissionExperiment E continued b).ground.μ.real (stream b))
    (hstart : ∀ b : Bool, ∀ ω ∈ (stream b), ‖((omissionExperiment E continued b).start.state ω).val-((R b) ω).start.val‖ ≤ (d0 b))
    (hd0 : ∀ b : Bool, 0 ≤ (d0 b))
    (hL : ∀ b : Bool, 0 ≤ (L b))
    (hdelta : ∀ b : Bool, 0 ≤ (delta b))
    (hmismatch : ∀ b : Bool, ∀ ω ∈ (stream b), IntervalIntegrable ((mismatch b) ω) volume 0 H)
    (hbudget : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ),
      (∫ z in (0:ℝ)..(t:ℝ), (mismatch b) ω z) ≤ (delta b))
    (hdrift : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      ‖assembledDrift (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
          (((omissionExperiment E continued b).supportHistory ω).pulse t) s -
        learningForcing (omissionExperiment E continued b).mind.drift H.coe_nonneg ((R b) ω).input ((R b) ω).mode ((R b) ω).path t‖ ≤
        (L b)*‖s-((R b) ω).path t‖+(mismatch b) ω t)
    (hloading : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ j,
      ∑ k, ((omissionExperiment E continued b).mind.amplitude (s,((omissionExperiment E continued b).supportHistory ω).input t,
        ((omissionExperiment E continued b).supportHistory ω).pulse t) j k)^2 ≤ (loading b) j^2)
    (hclearance : ∀ b : Bool, 2*((d0 b)+‖(allowance b)‖+(delta b))*Real.exp (2*(L b)*H) < (clearance b))
    (hne : correct ≠ wrong)
    {h p U a f w0 v0 : ℝ}
    (Fcorrect Falt : Bool → ℝ → ℝ)
    {lowerLink upperLink : Bool → ℝ}
    (hh : 0 ≤ h)
    (hhp : h ≤ p)
    (hpU : p ≤ U)
    (hUH : U ≤ H)
    (ha : 0 < a)
    (hf : 0 ≤ f)
    (hw0 : 0 ≤ w0)
    (hFc : ∀ b : Bool, ∀ t ∈ Icc (if b then h else 0) U, 0 ≤ Fcorrect b t)
    (hFa : ∀ b : Bool, ∀ t ∈ Icc (0:ℝ) U, 0 ≤ Falt b t)
    (hFci : ∀ b : Bool, IntervalIntegrable (Fcorrect b) volume (if b then h else 0) U)
    (hFai : ∀ b : Bool, IntervalIntegrable (Falt b) volume 0 U)
    (hinit : ∀ b : Bool, ∀ ω ∈ (stream b),
      mindRelation ((omissionExperiment E continued b).start.state ω).val correct cue = w0 ∧
      mindRelation ((omissionExperiment E continued b).start.state ω).val wrong alternative = v0)
    (hweakening : ∀ b : Bool, b = true → ∀ ω ∈ (stream b),
      ∀ t : HorizonTime (H:ℝ), (t:ℝ) ≤ h →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      let gain := (omissionExperiment E continued b).mind.gain (fun k j ↦ |assembledResidual (omissionExperiment E continued b).mind.drift
        (((omissionExperiment E continued b).supportHistory ω).input t) s k j|)
      let pr := (omissionExperiment E continued b).mind.presence (mindTrace s cue)
      let er := (omissionExperiment E continued b).mind.drive (((omissionExperiment E continued b).supportHistory ω).input t correct)
        (((omissionExperiment E continued b).supportHistory ω).pulse t correct) (mindValue s correct)
      er = 0 ∧ a ≤ writerLoss (omissionExperiment E continued b).mind.β gain pr (mindActivity s cue) (mindActivity s correct) ∧
        writerForcing (omissionExperiment E continued b).mind.β gain pr 0
          (∑ j ∈ Finset.univ.erase cue, mindRelation s correct j*mindActivity s j)
          (mindActivity s correct) ≤ f)
    (hcorrectWrites : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ),
      (if b then h else 0) ≤ (t:ℝ) → (t:ℝ) ≤ U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      |assembledDrift (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (.inl (correct,cue))| ≤ Fcorrect b t)
    (haltWrites : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ≤ U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      |assembledDrift (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (.inl (wrong,alternative))| ≤ Falt b t)
    (hlo : ∀ b : Bool, 0 ≤ (lowerLink b))
    (hhi : ∀ b : Bool, 0 ≤ (upperLink b))
    (hpaidLower : ∀ b : Bool, (lowerLink b) ≤ if b then
      v0-(∫ t in (0:ℝ)..U, Falt b t)-2*(allowance b) (.inl (wrong,alternative)) else
      w0-(∫ t in (0:ℝ)..U, Fcorrect b t)-2*(allowance b) (.inl (correct,cue)))
    (hpaidUpper : ∀ b : Bool, (if b then
      omissionContinuedUpper w0 a f h (∫ t in h..U, Fcorrect b t) ((allowance b) (.inl (correct,cue))) else
      v0+(∫ t in (0:ℝ)..U, Falt b t)+2*(allowance b) (.inl (wrong,alternative))) ≤ (upperLink b))
    (hseparation : upperLink true < lowerLink false)
    {cueLower cueUpper restLower restUpper loadLower loadUpper lower start : Bool → ℝ}
    (upper startUpper valueBill : Bool → Fin N → ℝ)
    (hcueLower : ∀ b : Bool, 0 ≤ (cueLower b))
    (hloadLower : ∀ b : Bool, 0 < (loadLower b))
    (hreadCoefficients : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc p U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) →
      (cueLower b) ≤ mindActivity s (if b then alternative else cue) ∧ mindActivity s (if b then cue else alternative) ≤ (cueUpper b) ∧
      (restLower b) ≤ otherInput (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (if b then wrong else correct) (if b then alternative else cue) ∧
      otherInput (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (if b then correct else wrong) (if b then cue else alternative) ≤ (restUpper b) ∧
      otherLoad (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (if b then wrong else correct) ≤ (loadUpper b) ∧
      (loadLower b) ≤ otherLoad (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
        (((omissionExperiment E continued b).supportHistory ω).pulse t) s (if b then correct else wrong))
    (hreadLower : ∀ b : Bool, (lower b) ≤ max ((omissionExperiment E continued b).mind.transform.ψ ((lowerLink b)*(cueLower b)+(restLower b))/
      ((omissionExperiment E continued b).mind.transform.ψ ((lowerLink b)*(cueLower b)+(restLower b))+(loadUpper b))-(omissionExperiment E continued b).mind.activity.g) 0)
    (hreadUpper : ∀ b : Bool, max ((omissionExperiment E continued b).mind.transform.ψ ((upperLink b)*(cueUpper b)+(restUpper b))/
      ((omissionExperiment E continued b).mind.transform.ψ ((upperLink b)*(cueUpper b)+(restUpper b))+(loadLower b))-(omissionExperiment E continued b).mind.activity.g) 0 ≤
        (upper b) (if b then correct else wrong))
    (hotherOutputs : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc p U →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ i, i ≠ (if b then wrong else correct) → i ≠ (if b then correct else wrong) →
      (omissionExperiment E continued b).mind.reads.outputs i = true →
      normalizedTarget (omissionExperiment E continued b).mind.activity.σ (omissionExperiment E continued b).mind.activity.g
        (assembledInputs (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
          (((omissionExperiment E continued b).supportHistory ω).pulse t) s) i ≤ (upper b) i)
    (hvalue : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc p U →
      ∀ s : MindState (Fin N) n T Λ, ∀ hs : PhysicalMindState s,
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ i,
      |(omissionExperiment E continued b).mind.reads.output (physicalReadState i ⟨s,hs⟩)-mindActivity s i| ≤ (valueBill b) i)
    (hreadStart : ∀ b : Bool, ∀ ω ∈ (stream b),
      (start b)+2*((d0 b)+‖(allowance b)‖+(delta b))*Real.exp (2*(L b)*H) ≤
        mindActivity (((R b) ω).path ⟨p,hh.trans hhp,hpU.trans hUH⟩) (if b then wrong else correct) ∧
      ∀ i, i ≠ (if b then wrong else correct) → (omissionExperiment E continued b).mind.reads.outputs i = true →
        mindActivity (((R b) ω).path ⟨p,hh.trans hhp,hpU.trans hUH⟩) i+
          2*((d0 b)+‖(allowance b)‖+(delta b))*Real.exp (2*(L b)*H) ≤ (startUpper b) i)
    {restBegin restEnd residual : ℝ}
    (restStart restTarget : Bool → Fin N → ℝ)
    (hr0 : 0 ≤ restBegin)
    (hrr : restBegin ≤ restEnd)
    (hrp : restEnd ≤ p)
    (hrestStart : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ i,
      mindActivity (((R b) ω).path ⟨restBegin,hr0,hrr.trans (hrp.trans (hpU.trans hUH))⟩) i+
        2*((d0 b)+‖(allowance b)‖+(delta b))*Real.exp (2*(L b)*H) ≤ (restStart b) i)
    (hquiet : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) ∈ Icc restBegin restEnd →
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ i,
      normalizedTarget (omissionExperiment E continued b).mind.activity.σ (omissionExperiment E continued b).mind.activity.g
        (assembledInputs (omissionExperiment E continued b).mind.drift (((omissionExperiment E continued b).supportHistory ω).input t)
          (((omissionExperiment E continued b).supportHistory ω).pulse t) s) i ≤ restTarget b i)
    (htail : ∀ b : Bool, ∀ i, referenceActivity (omissionExperiment E continued b).mind.activity.ν (restTarget b i) ((restStart b) i) (restEnd-restBegin)+
      4*(allowance b) (.inr (.inl i)) ≤ residual)
    (hearly : ∀ b : Bool, ∀ ω ∈ (stream b), ∀ t : HorizonTime (H:ℝ), (t:ℝ) < p →
      ∀ s : MindState (Fin N) n T Λ, ∀ hs : PhysicalMindState s,
      ‖s-((R b) ω).path t‖ ≤ (clearance b) → ∀ i, (omissionExperiment E continued b).mind.reads.outputs i = true →
      (omissionExperiment E continued b).mind.reads.output (physicalReadState i ⟨s,hs⟩) < (omissionExperiment E continued b).mind.reads.actionBar)
    (hout : ∀ b : Bool, (omissionExperiment E continued b).mind.reads.outputs (if b then wrong else correct) = true)
    (hstartBelow : ∀ b : Bool, (start b) < (omissionExperiment E continued b).mind.reads.actionBar+(valueBill b) (if b then wrong else correct)+
      4*(allowance b) (.inr (.inl (if b then wrong else correct))))
    (hgap : ∀ b : Bool, (omissionExperiment E continued b).mind.reads.actionBar+(valueBill b) (if b then wrong else correct)+4*(allowance b) (.inr (.inl (if b then wrong else correct))) < (lower b))
    (hdeadline : ∀ b : Bool, passageTime (omissionExperiment E continued b).mind.activity.ν (lower b) (start b)
      ((omissionExperiment E continued b).mind.reads.actionBar+(valueBill b) (if b then wrong else correct)+4*(allowance b) (.inr (.inl (if b then wrong else correct)))) ≤ U-p)
    (hexclude : ∀ b : Bool, ∀ i, i ≠ (if b then wrong else correct) → (omissionExperiment E continued b).mind.reads.outputs i = true →
      max ((startUpper b) i) ((upper b) i)+4*(allowance b) (.inr (.inl i))+(valueBill b) i <
        (omissionExperiment E continued b).mind.reads.actionBar)
    (hknown : ∀ ω, ∀ hist : FiniteActionHistory (Fin N),
      ChronologicalHistory hist → ∀ t ∈ Icc (0:ℝ) H,
      strictPastInput E.world.world t hist ω correct = 0 ∧
      strictPastInput continued.world t hist ω correct = 0 ∧
      (h ≤ t → strictPastInput E.world.world t hist ω = strictPastInput continued.world t hist ω) ∧
      (t < h → ∀ i, i ≠ cue → strictPastInput E.world.world t hist ω i =
        strictPastInput continued.world t hist ω i))
    {ε : ℝ}
    (hprice : (min 1 (failure false+∑ j ∈ Finset.univ.filter (fun j ↦ loading false j ≠ 0),
      2*Real.exp (-(allowance false j^2/(2*loading false j^2*H)))))+
      (min 1 (failure true+∑ j ∈ Finset.univ.filter (fun j ↦ loading true j ≠ 0),
      2*Real.exp (-(allowance true j^2/(2*loading true j^2*H))))) ≤ ε)
    (hε : ε < 1/2) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-ε ≤ E.ground.μ.real good ∧
      (∀ ω ∈ good,
        (∃ t ∈ Icc p U, (omissionExperiment E continued false).supportRecord H false 0 ω =
          (t,Sum.inl correct)) ∧
        (∃ t ∈ Icc p U, (omissionExperiment E continued true).supportRecord H false 0 ω =
          (t,Sum.inl wrong)) ∧
        (∀ i, |((omissionExperiment E continued false).supportHistory ω).x restEnd i-
          ((omissionExperiment E continued true).supportHistory ω).x restEnd i| ≤ residual) ∧
        (∀ t ∈ Icc p U,
          lowerLink false ≤ ((omissionExperiment E continued false).supportHistory ω).W t correct cue ∧
          ((omissionExperiment E continued false).supportHistory ω).W t wrong alternative ≤ upperLink false ∧
          lowerLink true ≤ ((omissionExperiment E continued true).supportHistory ω).W t wrong alternative ∧
          ((omissionExperiment E continued true).supportHistory ω).W t correct cue ≤ upperLink true ∧
          ((omissionExperiment E continued true).supportHistory ω).W t correct cue <
            ((omissionExperiment E continued false).supportHistory ω).W t correct cue) ∧
        (∀ t ∈ Icc (0:ℝ) H,
          ((omissionExperiment E continued false).supportHistory ω).input t correct = 0 ∧
          ((omissionExperiment E continued true).supportHistory ω).input t correct = 0) ∧
        (∀ hist : FiniteActionHistory (Fin N), ChronologicalHistory hist →
          ∀ t ∈ Icc (0:ℝ) H,
          (h ≤ t → strictPastInput E.world.world t hist ω = strictPastInput continued.world t hist ω) ∧
          (t < h → ∀ i, i ≠ cue → strictPastInput E.world.world t hist ω i =
            strictPastInput continued.world t hist ω i))) ∧
      (1-ε ≤ E.ground.μ.real {ω | ((omissionExperiment E continued false).supportRecord
        H false 0 ω).2 = Sum.inl correct}) ∧
      (E.ground.μ.real {ω | ((omissionExperiment E continued true).supportRecord
        H false 0 ω).2 = Sum.inl correct} ≤ ε) ∧
      (1-2*ε ≤ E.ground.μ.real {ω | ((omissionExperiment E continued false).supportRecord
        H false 0 ω).2 = Sum.inl correct}-E.ground.μ.real {ω |
        ((omissionExperiment E continued true).supportRecord H false 0 ω).2 = Sum.inl correct}) ∧
      0 < 1-2*ε := by
  exact omission_paired_event (E := E) (continued := continued) (correct := correct) (wrong := wrong) (cue := cue) (alternative := alternative) (H := H) (hH := hH) (R := R) (stream := stream) (allowance := allowance) (loading := loading) (mismatch := mismatch) (d0 := d0) (L := L) (delta := delta) (clearance := clearance) (failure := failure) (hallow := hallow) (hstream := hstream) (hmass := hmass) (hstart := hstart) (hd0 := hd0) (hL := hL) (hdelta := hdelta) (hmismatch := hmismatch) (hbudget := hbudget) (hdrift := hdrift) (hloading := hloading) (hclearance := hclearance) (hne := hne) (h := h) (p := p) (U := U) (a := a) (f := f) (w0 := w0) (v0 := v0) (Fcorrect := Fcorrect) (Falt := Falt) (lowerLink := lowerLink) (upperLink := upperLink) (hh := hh) (hhp := hhp) (hpU := hpU) (hUH := hUH) (ha := ha) (hf := hf) (hw0 := hw0) (hFc := hFc) (hFa := hFa) (hFci := hFci) (hFai := hFai) (hinit := hinit) (hweakening := hweakening) (hcorrectWrites := hcorrectWrites) (haltWrites := haltWrites) (hlo := hlo) (hhi := hhi) (hpaidLower := hpaidLower) (hpaidUpper := hpaidUpper) (hseparation := hseparation) (cueLower := cueLower) (cueUpper := cueUpper) (restLower := restLower) (restUpper := restUpper) (loadLower := loadLower) (loadUpper := loadUpper) (lower := lower) (start := start) (upper := upper) (startUpper := startUpper) (valueBill := valueBill) (hcueLower := hcueLower) (hloadLower := hloadLower) (hreadCoefficients := hreadCoefficients) (hreadLower := hreadLower) (hreadUpper := hreadUpper) (hotherOutputs := hotherOutputs) (hvalue := hvalue) (hreadStart := hreadStart) (restBegin := restBegin) (restEnd := restEnd) (residual := residual) (restStart := restStart) (restTarget := restTarget) (hr0 := hr0) (hrr := hrr) (hrp := hrp) (hrestStart := hrestStart) (hquiet := hquiet) (htail := htail) (hearly := hearly) (hout := hout) (hstartBelow := hstartBelow) (hgap := hgap) (hdeadline := hdeadline) (hexclude := hexclude) (hknown := hknown) (ε := ε) (hprice := hprice) (hε := hε)

end
end MindFormal

namespace MindFormal
noncomputable section

/-- 04.18 clause 5; ORDER L84. The omission-and-test subclass is nonempty on any supplied
completed one-source Brownian ground. P: the measurable sample space, EquationGround G and
CompletedEquationGround hG, which supply the original Brownian innovations and completion.
E: the theorem constructs the same admitted six-content mind, common physical start and two
causal worlds; they differ only in the already known question before time three and coincide
thereafter. All parameter, noise, reference, preparation, full-row coefficient, self-feedback,
quench, neutral-rest, common-query and native first-record obligations are conclusions.
The constructed family retains both II writers, full III, positive constant innovation in every
required activity/relation/value coordinate, zero-noise D4 traces and positive value reads.
The reference/first-exit estimates prove D1-D4 together on one measurable event through time
five, with finite query ramp/deadline, all output rivals and earlier outputs excluded. The
original native histories yield stopped correct-first probability at least 1-epsilon and
continued correct-first probability at most epsilon, hence gap at least 1-2 epsilon > 0,
where epsilon=2/51+2/41<1/2. Strict positive-denominator duration-cutoff conditions are proved.
U: none; no acquired state, intended response, certificate, independence or desired event is
supplied. This existential source family permits correlated positive innovations; it asserts
no probability ordering for an arbitrary fixed mind or an infinite testing horizon. The
unfolded certificates, complete assumption inventory and source correspondence are in L84.md. -/
@[clause "04.18" 5]
theorem result_04_18_nonempty_l84 {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω Unit) (hG : CompletedEquationGround G) :
    ∃ ν lam : ℚ, ∃ hν : 0 < ν, ∃ hlam : 0 < lam,
      OmissionTests.L84.builtOmissionFamily hν hlam G hG :=
  OmissionTests.L84.omission_family_nonempty G hG

end
end MindFormal
