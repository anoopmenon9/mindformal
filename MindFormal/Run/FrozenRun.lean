import MindFormal.Run.FrozenMargin
import MindFormal.Equations.PassageContinuation
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.15--02.19, 03.7--03.19: primitive data for any case of noise, a verified
reference and the already specified corridor controls. This bundle contains
no solved run, Tube, NativeSearch, passage bound or behavioral conclusion.
Output local Lipschitz regularity supplies the computed score allowance. -/
structure LiveData (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ)
    (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J]
    (𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  data : AmplitudeData Ω N n T Λ J 𝒩
  probability : IsProbabilityMeasure data.μ
  horizon : ℝ≥0
  reference : FrozenReference data.toPhysicalNoiseData.data horizon
  control : FrozenCorridorControl data.toPhysicalNoiseData reference
  output_regular : LocallyLipschitz data.reads.output

/-- 02.15--02.19, 03.7--03.19: the frozen-reference bundle for constant noise, the one built
case, with the matrix rows of the trace coordinates zero. -/
structure LiveBodyData (Ω : Type*) [MeasurableSpace Ω] (N n : ℕ)
    (T Λ J : Type*) [Fintype T] [Fintype Λ] [Fintype J] extends
    LiveData Ω N n T Λ J (constantCase Ω (CoordinateIndex (Fin N) n T Λ) J) where
  trace_zero : ∀ i l j, data.noise.matrix (.inr (.inr (.inr (i, l)))) j = 0

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

instance (C : LiveData Ω N n T Λ J 𝒩) : IsProbabilityMeasure C.data.μ := C.probability
instance (C : LiveData Ω N n T Λ J 𝒩) :
    IsProbabilityMeasure C.data.toPhysicalNoiseData.μ := C.probability

/-- 02.12: the actual constructed native action schedule, with its own clocks. -/
def LiveData.schedule (C : LiveData Ω N n T Λ J 𝒩) (z : Ω) :=
  (C.data.toPhysicalNoiseData.globalData z).native C.horizon false

/-- 02.12: an actual finite action-history slot, including its absence marker. -/
def LiveData.record (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (z : Ω) :
    ActionSlot (Fin N) :=
  (((C.data.toPhysicalNoiseData.globalData z).toFinite C.horizon).coupledHistory false).val.val k

/-- 02.15--02.19: observation of label i in native slot k within [L,U]. -/
def LiveData.act (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    (L U : ℝ) : Set Ω := {z | (C.record k z).2 = Sum.inl i ∧ (C.record k z).1 ∈ Icc L U}

/-- 02.20: the common measurable corridor is constructed from primitive data. -/
def LiveData.good (C : LiveData Ω N n T Λ J 𝒩) : Set Ω := C.control.good

/-- 02.20: the computed native output error, not a freely supplied tolerance. -/
def LiveData.error (C : LiveData Ω N n T Λ J 𝒩) : ℝ :=
  C.control.scoreError C.data.reads.output C.output_regular

/-- 02.20: reference output evaluated on the verified reference path. -/
def LiveData.score (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N) (t : ℝ) : ℝ :=
  frozenScoreReference C.reference C.data.reads.output i t

/-- 02.12, 03.7: the observed record is exactly the constructed native event,
including the empty branch. Primitive LiveData suffice; no slot or
identification of event records is assumed. -/
theorem live_record_eq (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (z : Ω) :
    C.record k z = ((C.schedule z).search k).event.elim
      (emptyActionSlot (Fin N)) (fun p ↦ (p.1,Sum.inl p.2)) := by
  have hh := (physical_coupled_solution
    ((C.data.toPhysicalNoiseData.globalData z).toFinite C.horizon)).2 false
  unfold LiveData.record
  rw [hh]
  change (match (C.data.toPhysicalNoiseData.globalData z).finiteEvent C.horizon false k with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1,Sum.inl p.2)) = _
  rw [← physicalGlobal_native_event]
  change (match ((C.schedule z).search k).event with
    | none => emptyActionSlot (Fin N)
    | some p => (p.1,Sum.inl p.2)) = _
  cases he : ((C.schedule z).search k).event <;> rfl

/-- 02.15--02.19, 03.7: the actual label/window observation is equivalent to
an attained native event with that time and label. No externally supplied
schedule or forced event is used; LiveData construct them. -/
theorem live_act_iff (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) (L U : ℝ) (z : Ω) :
    z ∈ C.act k i L U ↔ ∃ t, ((C.schedule z).search k).event = some (t,i) ∧ t ∈ Icc L U := by
  unfold LiveData.act
  rw [mem_ofPred_eq,live_record_eq]
  cases he : ((C.schedule z).search k).event with
  | none => simp [emptyActionSlot]
  | some p => cases p; simp

/-- 02.20, all body uses: primitive data/reference/control imply the same
measurable good event and its failure allowance. No probability conclusion
is provided as a premise of LiveData. -/
theorem live_good_spec (C : LiveData Ω N n T Λ J 𝒩) :
    MeasurableSet C.good ∧ 1-C.control.failure ≤ C.data.μ.real C.good ∧
      C.data.μ.real C.goodᶜ ≤ C.control.failure := by
  have h := frozen_good_spec C.control
  refine ⟨h.1,h.2.1,?_⟩
  have hc := probReal_add_probReal_compl (μ := C.data.μ) h.1
  have hm : 1-C.control.failure ≤ C.data.μ.real C.control.good := h.2.1
  change C.data.μ.real C.control.goodᶜ ≤ C.control.failure
  linarith

/-- 02.15 step 3, 02.19 F8, 03.15 S2, 03.18 FR10, 03.19 OC13:
the entry's reference score margins on a native search window. From phase
until L all outputs are below threshold minus computed error; i reaches
threshold plus error at U; every rival stays below threshold minus error through U. Release
bounds are separate because the clock is the actual native clock. -/
structure LiveWindowMargins (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N)
    (L U : ℝ) where
  phase : ℝ
  phase_nonneg : 0 ≤ phase
  phase_lower : phase ≤ L
  lower_nonneg : 0 ≤ L
  ordered : L ≤ U
  within : U ≤ C.horizon
  output : C.data.reads.outputs i = true
  winner : C.data.reads.actionBar+C.error ≤ C.score i U
  before : ∀ j, C.data.reads.outputs j = true → ∀ t ∈ Ico phase L,
    C.score j t < C.data.reads.actionBar-C.error
  rivals : ∀ j, j ≠ i → C.data.reads.outputs j = true → ∀ t ∈ Icc phase U,
    C.score j t < C.data.reads.actionBar-C.error

/-- 02.15 step 3, 02.18 (18.2), 02.19 F8: reference score margins and
the entry's actual remaining-release bounds. The native schedule itself is
constructed from C; this contains no observed label or probability premise. -/
structure LiveWindowCalibration (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) (L U : ℝ) where
  margins : LiveWindowMargins C i L U
  release : ∀ z ∈ C.good, margins.phase ≤ (C.schedule z).release k ∧
    (C.schedule z).release k ≤ U

/-- 02.15 step 3, 02.19 F8, 03.15 S2, 03.18 FR10: on the constructed good
event, the specified reference margins and actual release<=U derive the next
native label i and its time in [L,U]. k is the actual slot, not a supplied
search. This theorem does not certify a training protocol or later score
calibration; those remain row-specific hypotheses where needed. -/
theorem live_window_on_good (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) {L U : ℝ} (m : LiveWindowMargins C i L U)
    (hrelease : ∀ z ∈ C.good, m.phase ≤ (C.schedule z).release k ∧
      (C.schedule z).release k ≤ U) :
    C.good ⊆ C.act k i L U := by
  intro z hz
  let s := (C.schedule z).search k
  have hu0 : 0 ≤ U := m.lower_nonneg.trans m.ordered
  have hd := (abs_le.mp ((C.control.scoreTube _ C.output_regular).distance
    z hz i U ⟨hu0,m.within⟩)).1
  have hq : 0 ≤ C.data.reads.guards false
      ((C.data.toPhysicalNoiseData.globalData z).realPath U) i := by
    simp only [PhysicalNativeReads.guards,ContinuousMap.coe_mk,Bool.false_eq_true,
      ite_false,m.output,ite_true]
    change 0 ≤ frozenScoreActual C.data.toPhysicalNoiseData C.data.reads.output z i U - _
    have hw := m.winner
    change _ + C.control.scoreError C.data.reads.output C.output_regular ≤
      frozenScoreReference C.reference C.data.reads.output i U at hw
    linarith
  obtain ⟨t,j,he,htu⟩ := native_qualified_by s ⟨(hrelease z hz).2,m.within⟩ i hq
  have hat := s.attained t j he
  have htphase : m.phase ≤ t := (hrelease z hz).1.trans hat.1
  have ht0 : 0 ≤ t := m.phase_nonneg.trans htphase
  have hout : C.data.reads.outputs j = true := by
    by_contra hn
    have hf : C.data.reads.outputs j = false := Bool.eq_false_iff.mpr hn
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    simp [PhysicalNativeReads.guards,hf] at ha
    norm_num at ha
  have hqual : C.data.reads.actionBar ≤
      frozenScoreActual C.data.toPhysicalNoiseData C.data.reads.output z j t := by
    have ha := hat.2.2
    change 0 ≤ C.data.reads.guards false _ j at ha
    simpa [PhysicalNativeReads.guards,hout,frozenScoreActual] using ha
  have hdt := (abs_le.mp ((C.control.scoreTube _ C.output_regular).distance
    z hz j t ⟨ht0,htu.trans m.within⟩)).2
  have hj : j = i := by
    by_contra hn
    have hr := m.rivals j hn hout t ⟨htphase,htu⟩
    change frozenScoreReference C.reference C.data.reads.output j t <
      _-C.control.scoreError C.data.reads.output C.output_regular at hr
    linarith
  have hlt : L ≤ t := by
    by_contra hn
    have hr := m.before j hout t ⟨htphase,lt_of_not_ge hn⟩
    change frozenScoreReference C.reference C.data.reads.output j t <
      _-C.control.scoreError C.data.reads.output C.output_regular at hr
    linarith
  apply (live_act_iff C k i L U z).mpr
  exact ⟨t,hj ▸ he,hlt,htu⟩

/-- 02.15 step 3, 02.19 F8, 03.15 S2, 03.18 FR10: the constructed native
label/time-window event has probability at least 1-failure. Hypotheses are
primitive LiveData, its reference score margins, and the actual release
bound through the horizon; no Tube, Run, Native or probability premise occurs. -/
theorem live_window_probability (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) {L U : ℝ} (m : LiveWindowMargins C i L U)
    (hrelease : ∀ z ∈ C.good, m.phase ≤ (C.schedule z).release k ∧
      (C.schedule z).release k ≤ U) :
    1-C.control.failure ≤ C.data.μ.real (C.act k i L U) := by
  exact (live_good_spec C).2.1.trans (measureReal_mono
    (live_window_on_good C k i m hrelease))

/-- 02.19 F9, 03.15 S3, 03.18 FR11: uncensored actual global action time.
The zero value on permanent absence is used only with an explicit almost-sure
completion hypothesis in every unrestricted-mean theorem below. -/
def LiveData.latency (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (z : Ω) : ℝ :=
  (C.data.toPhysicalNoiseData.globalData z).event false k |>.elim 0 Prod.fst

/-- 02.19 F9, 03.15 S3, 03.18 FR11: the uncensored global latency is
nonnegative, including its absence default. This follows from the actual
global native event and does not assume a latency sign or a solved record. -/
theorem live_latency_nonneg (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (z : Ω) :
    0 ≤ C.latency k z := by
  unfold LiveData.latency
  cases he : (C.data.toPhysicalNoiseData.globalData z).event false k with
  | none => exact le_rfl
  | some p => exact physicalGlobal_event_nonneg _ _ _ _ he

/-- 02.19 F8--F9, 03.15 S2--S3: an observed finite slot is the same timed
global event, and hence the uncensored latency lies in the observed interval.
No completion or identification assumption is needed on this event. -/
theorem live_act_latency (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) (L U : ℝ) {z : Ω} (hz : z ∈ C.act k i L U) :
    C.latency k z ∈ Icc L U ∧
      (C.data.toPhysicalNoiseData.globalData z).event false k ≠ none := by
  obtain ⟨t,he,ht⟩ := (live_act_iff C k i L U z).mp hz
  rw [show ((C.schedule z).search k).event =
    (C.data.toPhysicalNoiseData.globalData z).finiteEvent C.horizon false k from
      physicalGlobal_native_event _ _ _ _,physicalGlobal_event_eq] at he
  unfold LiveData.latency
  cases hg : (C.data.toPhysicalNoiseData.globalData z).event false k with
  | none => simp [hg,censorNativeEvent] at he
  | some p =>
    simp only [hg,censorNativeEvent] at he
    split_ifs at he with hh
    · have hp : p = (t,i) := Option.some.inj he
      subst p
      exact ⟨ht,Option.some_ne_none _⟩

/-- 02.19, 03.15: a certified finite native record also identifies the
uncensored global label. This proves the link needed for a lab error count
that retains actions after H instead of counting a timeout as an error. -/
theorem live_act_global_label (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ)
    (i : Fin N) {L U : ℝ} {z : Ω} (hz : z ∈ C.act k i L U) :
    ((C.data.toPhysicalNoiseData.globalData z).event false k).map Prod.snd = some i := by
  obtain ⟨t,he,_⟩ := (live_act_iff C k i L U z).mp hz
  rw [show ((C.schedule z).search k).event =
    (C.data.toPhysicalNoiseData.globalData z).finiteEvent C.horizon false k from
      physicalGlobal_native_event _ _ _ _,physicalGlobal_event_eq] at he
  cases hg : (C.data.toPhysicalNoiseData.globalData z).event false k with
  | none => simp [hg,censorNativeEvent] at he
  | some p =>
    simp only [hg,censorNativeEvent] at he
    split_ifs at he with hh
    have hp : p = (t,i) := Option.some.inj he
    rw [hp]; rfl

/-- 02.15, 02.18, 03.12, 03.19: a first action uses the proved initial
native release zero. With source reference margins whose phase is zero, the
constructed first label and time have probability at least 1-failure. -/
theorem live_first_window (C : LiveData Ω N n T Λ J 𝒩) (i : Fin N)
    {L U : ℝ} (m : LiveWindowMargins C i L U) (hphase : m.phase = 0) :
    C.good ⊆ C.act 0 i L U ∧
      1-C.control.failure ≤ C.data.μ.real (C.act 0 i L U) := by
  have hr : ∀ z ∈ C.good, m.phase ≤ (C.schedule z).release 0 ∧
      (C.schedule z).release 0 ≤ U := by
    intro z _
    rw [(C.schedule z).initial_release,hphase]
    exact ⟨le_rfl,m.lower_nonneg.trans m.ordered⟩
  exact ⟨live_window_on_good C 0 i m hr,live_window_probability C 0 i m hr⟩

/-- 02.19 F8, 03.15 S2, 03.18 FR10: the lower endpoint is the maximum
of the score crossing lower bound and the actual native release lower bound.
Only the reference margins and release bounds are supplied; the recorded
time, label and the maximum bound are consequences of native attainment. -/
theorem live_release_window (C : LiveData Ω N n T Λ J 𝒩) (k : ℕ) (i : Fin N)
    {L U r : ℝ} (m : LiveWindowCalibration C k i L U)
    (hr : ∀ z ∈ C.good, r ≤ (C.schedule z).release k) :
    C.good ⊆ C.act k i (max L r) U := by
  intro z hz
  obtain ⟨t,he,ht⟩ := (live_act_iff C k i L U z).mp
    (live_window_on_good C k i m.margins m.release hz)
  exact (live_act_iff C k i (max L r) U z).mpr
    ⟨t,he,max_le ht.1 ((hr z hz).trans (((C.schedule z).search k).attained t i he).1),ht.2⟩

/-- 02.17 (17.1): the second action is searched using the actual first
action plus the native pause. Two reference score windows, phase zero for
the first, and phase/release headroom for the second imply both observed
records and the stronger max(first-lower+pause,second-lower) lower bound.
The native release relation and absence of a forced second record are proved. -/
theorem live_two_windows (C : LiveData Ω N n T Λ J 𝒩) (i j : Fin N)
    {L₁ U₁ L₂ U₂ : ℝ} (m₁ : LiveWindowMargins C i L₁ U₁)
    (m₂ : LiveWindowMargins C j L₂ U₂) (hphase : m₁.phase = 0)
    (hp : m₂.phase ≤ L₁+C.data.pause false)
    (hu : U₁+C.data.pause false ≤ U₂) :
    C.good ⊆ C.act 0 i L₁ U₁ ∩
      C.act 1 j (max L₂ (L₁+C.data.pause false)) U₂ := by
  have hf := (live_first_window C i m₁ hphase).1
  have hr (z : Ω) (hz : z ∈ C.good) :
      m₂.phase ≤ (C.schedule z).release 1 ∧ (C.schedule z).release 1 ≤ U₂ := by
    obtain ⟨t,he,ht⟩ := (live_act_iff C 0 i L₁ U₁ z).mp (hf hz)
    have hn := (C.schedule z).next_release 0 t i he
    change (C.schedule z).release 1 = t+C.data.pause false at hn
    rw [hn]
    constructor <;> linarith [ht.1,ht.2]
  have hs := live_window_on_good C 1 j m₂ hr
  intro z hz
  refine ⟨hf hz,?_⟩
  obtain ⟨t,he,ht⟩ := (live_act_iff C 0 i L₁ U₁ z).mp (hf hz)
  obtain ⟨s,he₂,ht₂⟩ := (live_act_iff C 1 j L₂ U₂ z).mp (hs hz)
  have hn := (C.schedule z).next_release 0 t i he
  have hl := ((C.schedule z).search 1).attained s j he₂
  change (C.schedule z).release 1 = t+C.data.pause false at hn
  rw [hn] at hl
  exact (live_act_iff C 1 j _ U₂ z).mpr
    ⟨s,he₂,⟨max_le ht₂.1 (by linarith [ht.1,hl.1]),ht₂.2⟩⟩

end
end MindFormal
