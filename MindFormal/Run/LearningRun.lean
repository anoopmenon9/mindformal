import MindFormal.Run.LearningTubes
import MindFormal.Equations.PassageContinuation
import MindFormal.Run.FrozenRun
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 04.20, 05.14; 02.15--02.19, 03.7--03.19: primitive data for any case of noise, a verified
reference and the already specified corridor controls. This bundle contains
no solved ACTUAL run, Tube, NativeSearch, passage
bound or behavioral conclusion; its deterministic reference equation is verified.
Output local Lipschitz regularity supplies the computed score allowance. -/
structure LearningRun (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ)
    (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J]
    (𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  data : AmplitudeData Ω N n T Λ J 𝒩
  probability : IsProbabilityMeasure data.μ
  horizon : ℝ≥0
  reference : Ω → LearningReference data.toPhysicalNoiseData.data horizon
  control : LearningCorridorControl data.toPhysicalNoiseData reference
  output_regular : LocallyLipschitz data.reads.output

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

instance (C : LearningRun Ω N n T Λ J 𝒩) : IsProbabilityMeasure C.data.μ := C.probability
instance LearningRun.physicalProbability (C : LearningRun Ω N n T Λ J 𝒩) :
    IsProbabilityMeasure C.data.toPhysicalNoiseData.μ := C.probability

/-- 04.20, 05.14; 02.12: the actual constructed native action schedule, with its own clocks. -/
def LearningRun.schedule (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) :=
  (C.data.toPhysicalNoiseData.globalData z).native C.horizon false

/-- 04.20, 05.14; 02.12: an actual finite action-history slot, including its absence marker. -/
def LearningRun.record (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (z : Ω) :
    ActionSlot (Fin N) :=
  (((C.data.toPhysicalNoiseData.globalData z).toFinite C.horizon).coupledHistory false).val.val k

/-- 04.20, 05.14; 02.15--02.19: observation of label i in native slot k within [L,U]. -/
def LearningRun.act (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    (L U : ℝ) : Set Ω := {z | (C.record k z).2 = Sum.inl i ∧ (C.record k z).1 ∈ Icc L U}

/-- 04.20, 05.14; 02.20: the common measurable corridor is constructed from primitive data. -/
def LearningRun.good (C : LearningRun Ω N n T Λ J 𝒩) : Set Ω := C.control.good

/-- 04.20, 05.14; 02.20: the computed native output error, not a freely supplied tolerance. -/
def LearningRun.error (C : LearningRun Ω N n T Λ J 𝒩) : ℝ :=
  C.control.scoreError C.data.reads.output C.output_regular

/-- 04.20, 05.14; 02.20: reference output evaluated on the verified reference path. -/
def LearningRun.score (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N) (t : ℝ) : ℝ :=
  learningScoreReference C.reference C.data.reads.output z i t

/-- 04.20, 05.14; 02.12, 03.7: the observed record is exactly the constructed native event,
including the empty branch. Primitive LearningRun suffice; no slot or
identification of event records is assumed. -/
theorem learningRun_record_eq (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) (z : Ω) :
    C.record k z = ((C.schedule z).search k).event.elim
      (emptyActionSlot (Fin N)) (fun p ↦ (p.1,Sum.inl p.2)) := by
  have hh := (physical_coupled_solution
    ((C.data.toPhysicalNoiseData.globalData z).toFinite C.horizon)).2 false
  unfold LearningRun.record
  rw [hh]
  change (match (C.data.toPhysicalNoiseData.globalData z).finiteEvent C.horizon false k with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1,Sum.inl p.2)) = _
  rw [← physicalGlobal_native_event]
  change (match ((C.schedule z).search k).event with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1,Sum.inl p.2)) = _
  cases he : ((C.schedule z).search k).event <;> rfl

/-- 04.20, 05.14; 02.12, 03.7: each actual action slot is measurable from primitive data.
This composes the proved native-history adaptation with coordinate evaluation;
measurability of any solved path, report time or event is not a hypothesis. -/
theorem learningRun_record_measurable (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ) :
    Measurable (C.record k) := by
  have hm := ((physicalBrownian_adapted_stopping C.data.toPhysicalNoiseData).2.1
    C.horizon).mono (C.data.filtration.le C.horizon) le_rfl
  exact (measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply false).comp hm)))

/-- 04.20, 05.14; 02.15--02.19, 03.7: the actual label/window observation is equivalent to
an attained native event with that time and label. No externally supplied
schedule or forced event is used; LearningRun construct them. -/
theorem learningRun_act_iff (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) (L U : ℝ) (z : Ω) :
    z ∈ C.act k i L U ↔ ∃ t, ((C.schedule z).search k).event = some (t,i) ∧ t ∈ Icc L U := by
  unfold LearningRun.act
  rw [mem_ofPred_eq,learningRun_record_eq]
  cases he : ((C.schedule z).search k).event with
  | none => simp [emptyActionSlot]
  | some p => cases p; simp

/-- 04.20, 05.14; 02.20, all body uses: primitive data/reference/control imply the same
measurable good event and its failure allowance. No probability conclusion
is provided as a premise of LearningRun. -/
theorem learningRun_good_spec (C : LearningRun Ω N n T Λ J 𝒩) :
    MeasurableSet C.good ∧ 1-C.control.failure ≤ C.data.μ.real C.good ∧
      C.data.μ.real C.goodᶜ ≤ C.control.failure := by
  have h := learning_good_spec C.control
  refine ⟨h.1,h.2.1,?_⟩
  have hc := probReal_add_probReal_compl (μ := C.data.μ) h.1
  have hm : 1-C.control.failure ≤ C.data.μ.real C.control.good := h.2.1
  change C.data.μ.real C.control.goodᶜ ≤ C.control.failure
  linarith

/-- 04.20, 05.14; 02.15 step 3, 02.19 F8, 03.15 S2, 03.18 FR10, 03.19 OC13:
the entry's reference score margins on a native search window. From phase
until L all outputs are below threshold minus computed error; i reaches
threshold plus error at U; every rival stays below threshold minus error through U. Release
bounds are separate because the clock is the actual native clock. -/
structure LearningWindowMargins (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (i : Fin N)
    (L U : ℝ) where
  phase : ℝ
  phase_nonneg : 0 ≤ phase
  phase_lower : phase ≤ L
  lower_nonneg : 0 ≤ L
  ordered : L ≤ U
  within : U ≤ C.horizon
  output : C.data.reads.outputs i = true
  winner : C.data.reads.actionBar+C.error ≤ C.score z i U
  before : ∀ j, C.data.reads.outputs j = true → ∀ t ∈ Ico phase L,
    C.score z j t < C.data.reads.actionBar-C.error
  rivals : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc phase U,
    C.score z j t < C.data.reads.actionBar-C.error

/-- 04.20, 05.14; 02.15 step 3, 02.18 (18.2), 02.19 F8: reference score margins and
the entry's actual remaining-release bounds. The native schedule itself is
constructed from C; this contains no observed label or probability premise. -/
structure LearningWindowCalibration (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) (L U : ℝ) where
  margins : ∀ z ∈ C.good, LearningWindowMargins C z i L U
  release : ∀ z (hz : z ∈ C.good), (margins z hz).phase ≤ (C.schedule z).release k ∧
    (C.schedule z).release k ≤ U

/-- 04.20, 05.14; 02.15 step 3, 02.19 F8, 03.15 S2, 03.18 FR10: on the constructed good
event, the specified reference margins and actual release<=U derive the next
native label i and its time in [L,U]. k is the actual slot, not a supplied
search. This theorem does not certify a training protocol or later score
calibration; those remain row-specific hypotheses where needed. -/
theorem learningRun_window_at (C : LearningRun Ω N n T Λ J 𝒩) (z : Ω) (hz : z ∈ C.good)
    (k : ℕ) (i : Fin N) {L U : ℝ} (m : LearningWindowMargins C z i L U)
    (hrelease : m.phase ≤ (C.schedule z).release k ∧ (C.schedule z).release k ≤ U) :
    z ∈ C.act k i L U := by
  let s := (C.schedule z).search k
  have hu0 : 0 ≤ U := m.lower_nonneg.trans m.ordered
  have hd := (abs_le.mp (learning_score_distance C.control _ C.output_regular
    z hz i U ⟨hu0,m.within⟩)).1
  have hq : 0 ≤ C.data.reads.guards false
      ((C.data.toPhysicalNoiseData.globalData z).realPath U) i := by
    simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,Bool.false_eq_true,
      ite_false,m.output,ite_true]
    change 0 ≤ learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i U - _
    have hw := m.winner
    change _ + C.control.scoreError C.data.reads.output C.output_regular ≤
      learningScoreReference C.reference C.data.reads.output z i U at hw
    linarith
  obtain ⟨t,j,he,htu⟩ := native_qualified_by s ⟨hrelease.2,m.within⟩ i hq
  have hat := s.attained t j he
  have htphase : m.phase ≤ t := hrelease.1.trans hat.1
  have ht0 : 0 ≤ t := m.phase_nonneg.trans htphase
  have hout : C.data.reads.outputs j = true := by
    by_contra hn
    have hf : C.data.reads.outputs j = false := Bool.eq_false_iff.mpr hn
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    simp [PhysicalNativeReads.guards,hf] at ha
    norm_num at ha
  have hqual : C.data.reads.actionBar ≤
      learningScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t := by
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    simpa [PhysicalNativeReads.guards,hout,learningScoreActual] using ha
  have hdt := (abs_le.mp (learning_score_distance C.control _ C.output_regular
    z hz j t ⟨ht0,htu.trans m.within⟩)).2
  have hj : j = i := by
    by_contra hn
    have hr := m.rivals j hn hout t ⟨htphase,htu⟩
    change learningScoreReference C.reference C.data.reads.output z j t <
      _-C.control.scoreError C.data.reads.output C.output_regular at hr
    linarith
  have hlt : L ≤ t := by
    by_contra hn
    have hr := m.before j hout t ⟨htphase,lt_of_not_ge hn⟩
    change learningScoreReference C.reference C.data.reads.output z j t <
      _-C.control.scoreError C.data.reads.output C.output_regular at hr
    linarith
  apply (learningRun_act_iff C k i L U z).mpr
  exact ⟨t,hj ▸ he,hlt,htu⟩

/-- 04.20, 05.14; 02.15 step 3, 02.19 F8, 03.15 S2, 03.18 FR10: on the constructed good
event, the specified reference margins and actual release<=U derive the next
native label i and its time in [L,U]. k is the actual slot, not a supplied
search. This theorem does not certify a training protocol or later score
calibration; those remain row-specific hypotheses where needed. -/
theorem learningRun_window_on_good (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) {L U : ℝ} (m : ∀ z ∈ C.good, LearningWindowMargins C z i L U)
    (hrelease : ∀ z (hz : z ∈ C.good), (m z hz).phase ≤ (C.schedule z).release k ∧
      (C.schedule z).release k ≤ U) :
    C.good ⊆ C.act k i L U := by
  intro z hz
  exact learningRun_window_at C z hz k i (m z hz) (hrelease z hz)

/-- 04.20, 05.14; 02.15 step 3, 02.19 F8, 03.15 S2, 03.18 FR10: the constructed native
label/time-window event has probability at least 1-failure. Hypotheses are
primitive LearningRun, its reference score margins, and the actual release
bound through the horizon; no Tube, Run, Native or probability premise occurs. -/
theorem learningRun_window_probability (C : LearningRun Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) {L U : ℝ} (m : ∀ z ∈ C.good, LearningWindowMargins C z i L U)
    (hrelease : ∀ z (hz : z ∈ C.good), (m z hz).phase ≤ (C.schedule z).release k ∧
      (C.schedule z).release k ≤ U) :
    1-C.control.failure ≤ C.data.μ.real (C.act k i L U) := by
  exact (learningRun_good_spec C).2.1.trans (measureReal_mono
    (learningRun_window_on_good C k i m hrelease))


end
end MindFormal
