import MindFormal.Run.CoupledUniqueness
import MindFormal.Run.NativeScheduleMeasurability
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

/-- 02.12, B3: the variable slot of a finite typed history is jointly
measurable in history and natural index. Labels carry any measurable space;
no native-record or stochastic premise is used by this coding lemma. -/
theorem history_slot_measurable {C : Type*} [MeasurableSpace C] :
    Measurable (fun p : FiniteActionHistory C × ℕ ↦ p.1.val p.2) := by
  exact measurable_from_prod_countable_left fun j ↦
    (measurable_pi_apply j).comp measurable_subtype_coe

/-- 02.12, B3: truncating a finite typed history is jointly measurable
in the natural cutoff and history, with their product/subtype sigma algebras.
It introduces no native-event, response-map or amplitude hypothesis. -/
theorem historyTake_measurable {C : Type*} [MeasurableSpace C] :
    Measurable (fun p : ℕ × FiniteActionHistory C ↦ historyTake p.1 p.2) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)).ite
    (measurableSet_lt measurable_const measurable_fst) measurable_const

/-- 02.12: the real hit time encoded by a typed history slot; an empty
slot is sent past H. Native slots use the same sentinel as nativeHitTime. -/
def historySlotTime {C : Type*} (H : ℝ) (p : ActionSlot C) : ℝ :=
  if p.2 = Sum.inr () then H+1 else p.1

/-- 02.12, B3: the optional-time decoding of a typed slot is measurable
for finite labels and any real horizon. It includes the no-hit branch and
does not assume measurability of the slot-producing algorithm. -/
theorem historySlotTime_measurable {N : ℕ} (H : ℝ) :
    Measurable (historySlotTime (C := Fin N) H) := by
  have hs : MeasurableSet {p : ActionSlot (Fin N) | p.2 = Sum.inr ()} := by
    convert (measurable_snd (measurableSet_range_inr (α := Fin N) (β := Unit)) :
      MeasurableSet {p : ActionSlot (Fin N) | p.2 ∈ Set.range Sum.inr}) using 1
    ext p
    constructor
    · intro h; exact ⟨(), h.symm⟩
    · rintro ⟨u, hu⟩; cases u; exact hu.symm
  exact measurable_const.ite hs measurable_fst

/-- 02.12: decoding a native history slot recovers its exact optional
first-hit time for any native schedule and index. This is an algebraic
identity, including terminal slots, used for constant-additive coupling. -/
theorem native_history_slot_time {N : ℕ} {g v : ℝ → Fin N → ℝ} {H pause : ℝ}
    (s : NativeSchedule g v H pause) (j : ℕ) :
    historySlotTime H ((nativeActionHistory s).val j) = nativeHitTime (s.search j) := by
  cases he : (s.search j).event <;> simp [historySlotTime, nativeActionHistory,
    nativeHitTime, he, emptyActionSlot]

/-- 02.12: a merged prefix's next release is zero when no event is
accepted, and otherwise the last accepted history time plus its pause.
Full CoupledFlow/prefix invariants prove the formula; no release agreement
or post-deferral release convention is assumed. -/
theorem coupled_release_history {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) :
    P.release c = if P.count c = 0 then 0
      else ((P.history c).val.val (P.count c - 1)).1 + F.pause c := by
  cases hn : P.count c with
  | zero =>
    simp only [hn, ite_true, CoupledPrefix.release, (F.schedule P.history c).initial_release]
  | succ j =>
    obtain ⟨p, he⟩ := P.occupied c j (by omega)
    simp only [hn, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, P.records_eq c,
      nativePrefixHistory, historyTake, nativeActionHistory,
      show j < j+1 by omega, ite_true, he, CoupledPrefix.release,
      (F.schedule P.history c).next_release j p.1 p.2 he]

/-- 02.12: a clock advances its accepted count precisely when its
encoded next hit equals the merged switch. The no-hit sentinel is beyond H,
whereas the actual switch is at most H; native rules and the full prefix
invariants therefore justify the measurable equality test. -/
theorem coupled_stepCount_hit {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    {F : CoupledFlow H N E} (P : CoupledPrefix F) (c : Bool) :
    P.stepCount c = if nativeHitTime ((F.schedule P.history c).search (P.count c)) =
      P.nextValue then P.count c + 1 else P.count c := by
  unfold CoupledPrefix.stepCount nativeAdvance
  cases he : ((F.schedule P.history c).search (P.count c)).event with
  | none =>
    have hne : H+1 ≠ P.nextValue := by linarith [(coupled_next_bounds P).2]
    simp [he, nativeHitTime, hne]
  | some p =>
    have hi : (∃ i, p = (P.nextValue, i)) ↔ p.1 = P.nextValue := by
      constructor
      · rintro ⟨i, hi⟩; exact congrArg Prod.fst hi
      · intro ht; exact ⟨p.2, Prod.ext ht rfl⟩
    simp only [he, Option.some.injEq, hi, nativeHitTime, Option.elim_some]

/-- 02.12, B3: measurability of the stored history, two counts and cursor
of a parameterized actual prefix. The changing proof fields need no sigma algebra. -/
def CoupledPrefixMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]
    (F : Ω → CoupledFlow H N E) (P : ∀ z, CoupledPrefix (F z)) : Prop :=
  Measurable (fun z ↦ (P z).history) ∧
    (∀ c, Measurable (fun z ↦ (P z).count c)) ∧ Measurable (fun z ↦ ((P z).time : ℝ))

variable {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]

/-- 02.12, B3: the merged minimum switch is measurable for a measurable
family of actual prefixes. Hypotheses are arbitrary measurable parameters,
causal CoupledFlows, measurable pauses, and joint measurability of the native
histories observed on PRESCRIBED-history responses. That latter map precedes
coupling and follows from a measurable solver and native observations; its
physical primitive proof remains separate. No coupled-run measurability is
assumed. The physical application has constant additive amplitudes. -/
theorem coupled_next_measurable (F : Ω → CoupledFlow H N E)
    (hpause : ∀ c, Measurable (fun z ↦ (F z).pause c))
    (hrecords : ∀ c, Measurable (fun p : Ω × ClockHistories N ↦
      nativeActionHistory ((F p.1).schedule p.2 c)))
    (P : ∀ z, CoupledPrefix (F z)) (hP : CoupledPrefixMeasurable F P) :
    Measurable (fun z ↦ (P z).nextValue) := by
  classical
  have hr (c : Bool) : Measurable (fun z ↦ (P z).release c) := by
    have hslot := history_slot_measurable.comp
      ((measurable_subtype_coe.comp (hP.1.eval (a := c))).prodMk
        ((hP.2.1 c).sub (measurable_const (a := 1))))
    have hrel : Measurable (fun z ↦ if (P z).count c = 0 then (0 : ℝ)
        else (((P z).history c).val.val ((P z).count c - 1)).1 + (F z).pause c) :=
      (measurable_const (a := (0 : ℝ))).ite
      (measurableSet_eq_fun (hP.2.1 c) (measurable_const (a := 0)))
      (hslot.fst.add (hpause c))
    simpa only [Function.comp_def, ← coupled_release_history] using hrel
  have hh (c : Bool) : Measurable (fun z ↦
      nativeHitTime (((F z).schedule (P z).history c).search ((P z).count c))) := by
    have hs := history_slot_measurable.comp
      (((hrecords c).comp (measurable_id.prodMk hP.1)).prodMk (hP.2.1 c))
    simpa only [Function.comp_def, id_eq, native_history_slot_time] using
      (historySlotTime_measurable H).comp hs
  have hpend (c : Bool) : Measurable (fun z ↦ (P z).pending c) :=
    (hr c).ite (measurableSet_lt hP.2.2 (hr c)) measurable_const
  exact measurable_const.min (((hh false).min (hh true)).min ((hpend false).min (hpend true)))

/-- 02.12, B3: one actual merged step preserves measurable dependence
of histories, counts and cursor. The complete parameter assumptions are those
of coupled_next_measurable: measurable pauses and jointly measurable native
observations on prescribed responses, plus a measurable starting prefix.
Both simultaneous selections use the old state. No measurable coupled step
or assembled run is a premise; constant additive loading is the physical scope. -/
theorem coupled_step_measurable (F : Ω → CoupledFlow H N E)
    (hpause : ∀ c, Measurable (fun z ↦ (F z).pause c))
    (hrecords : ∀ c, Measurable (fun p : Ω × ClockHistories N ↦
      nativeActionHistory ((F p.1).schedule p.2 c)))
    (P : ∀ z, CoupledPrefix (F z)) (hP : CoupledPrefixMeasurable F P) :
    CoupledPrefixMeasurable F (fun z ↦ (P z).step) := by
  classical
  have hn := coupled_next_measurable F hpause hrecords P hP
  have hfull (c : Bool) := (hrecords c).comp (measurable_id.prodMk hP.1)
  have hcount (c : Bool) : Measurable (fun z ↦ (P z).stepCount c) := by
    have hhit := (historySlotTime_measurable H).comp
      (history_slot_measurable.comp ((hfull c).prodMk (hP.2.1 c)))
    simp only [Function.comp_def, id_eq, native_history_slot_time] at hhit
    have hm : Measurable (fun z ↦ if
        nativeHitTime (((F z).schedule (P z).history c).search ((P z).count c)) =
          (P z).nextValue then (P z).count c + 1 else (P z).count c) :=
      ((hP.2.1 c).add (measurable_const (a := 1))).ite
      (measurableSet_eq_fun hhit hn) (hP.2.1 c)
    simpa only [← coupled_stepCount_hit] using hm
  refine ⟨?_, hcount, hn⟩
  apply Measurable.of_eval
  intro c
  apply Measurable.subtype_mk
  exact historyTake_measurable.comp ((hcount c).prodMk (hfull c))

/-- 02.12, B3: the empty initial prefix is measurable in arbitrary
parameters for any family of causal CoupledFlows. Its histories, counts and
cursor are constant, so no measurable solver premise is needed at this point. -/
theorem coupled_initial_measurable (F : Ω → CoupledFlow H N E) :
    CoupledPrefixMeasurable F (fun z ↦ (F z).initial) := by
  exact ⟨measurable_const, fun _ ↦ measurable_const, measurable_const⟩

/-- 02.12, B3: resolving all initial zero-time hits is measurable under
measurable pauses and jointly measurable native records on prescribed
responses. The starting prefix and the merged step are already constructed;
no negativity of initial guards or coupled measurability premise is added.
The physical application remains the constant-additive class. -/
theorem coupled_initialized_measurable (F : Ω → CoupledFlow H N E)
    (hpause : ∀ c, Measurable (fun z ↦ (F z).pause c))
    (hrecords : ∀ c, Measurable (fun p : Ω × ClockHistories N ↦
      nativeActionHistory ((F p.1).schedule p.2 c))) :
    CoupledPrefixMeasurable F (fun z ↦ (F z).initialized) := by
  classical
  have hi := coupled_initial_measurable F
  have hs := coupled_step_measurable F hpause hrecords _ hi
  have hn := coupled_next_measurable F hpause hrecords _ hi
  have he := measurableSet_eq_fun hn (measurable_const (a := (0 : ℝ)))
  refine ⟨?_, fun c ↦ ?_, ?_⟩
  · have hm : Measurable (fun z ↦ if (F z).initial.nextValue = 0
        then (F z).initial.step.history else (F z).initial.history) := hs.1.ite he hi.1
    convert hm using 1
    funext z
    dsimp only [CoupledFlow.initialized]
    split_ifs <;> rfl
  · have hm : Measurable (fun z ↦ if (F z).initial.nextValue = 0
        then (F z).initial.step.count c else (F z).initial.count c) :=
      (hs.2.1 c).ite he (hi.2.1 c)
    convert hm using 1
    funext z
    dsimp only [CoupledFlow.initialized]
    split_ifs <;> rfl
  · have hm : Measurable (fun z ↦ if (F z).initial.nextValue = 0
        then ((F z).initial.step.time : ℝ) else ((F z).initial.time : ℝ)) := hs.2.2.ite he hi.2.2
    convert hm using 1
    funext z
    dsimp only [CoupledFlow.initialized]
    split_ifs <;> rfl

/-- 02.12, B3: every finite actual merged iteration is measurable in
arbitrary parameters, assuming measurable pauses and joint native-record
observations on prescribed responses. Induction includes initialization,
release/expiry-only switches and simultaneous hits. It assumes no measurable
coupled iteration or supplied event sequence; the physical scope is constant
additive loading. -/
theorem coupled_iterate_measurable (F : Ω → CoupledFlow H N E)
    (hpause : ∀ c, Measurable (fun z ↦ (F z).pause c))
    (hrecords : ∀ c, Measurable (fun p : Ω × ClockHistories N ↦
      nativeActionHistory ((F p.1).schedule p.2 c))) :
    ∀ j, CoupledPrefixMeasurable F (fun z ↦ (F z).iterate j) := by
  intro j
  induction j with
  | zero => exact coupled_initialized_measurable F hpause hrecords
  | succ j ih =>
    simpa only [CoupledFlow.iterate, Function.iterate_succ_apply'] using
      coupled_step_measurable F hpause hrecords _ ih

/-- 02.12: some finite initialized iteration reaches the horizon, under
the full causal CoupledFlow assumptions. This consequence of the proved
termination theorem supplies an existence witness for measurable least-index
selection, rather than assuming a terminating stochastic algorithm. -/
theorem coupled_horizon_exists (F : CoupledFlow H N E) :
    ∃ j, ((F.iterate j).time : ℝ) = H := by
  obtain ⟨j, _, _, ht, _, _⟩ := coupled_assembly F
  exact ⟨j, ht⟩

/-- 02.12: a step taken from any accepted prefix at H has both complete
native histories. Positive pauses and the proved step's strict next-hit
property force terminal deferral, including H=0. No complete-record premise
is added to the full causal flow and prefix invariants. -/
theorem coupled_horizon_step_complete {F : CoupledFlow H N E}
    (P : CoupledPrefix F) (ht : (P.time : ℝ) = H) :
    ∀ c, (P.step.history c).val = nativeActionHistory (F.schedule P.step.history c) := by
  have hn : P.nextValue = H := by linarith [(coupled_next_bounds P).1,
    (coupled_next_bounds P).2]
  intro c
  rw [P.step.records_eq c]
  apply nativePrefixHistory_complete
  cases he : ((F.schedule P.step.history c).search (P.step.count c)).event with
  | none => rfl
  | some p =>
    have hs := coupled_step_next_strict P c p.1 p.2 he
    have hb := ((F.schedule P.step.history c).search (P.step.count c)).attained p.1 p.2 he
    linarith [hb.2.1]

/-- 02.12: select the uniquely constructed native history pair. -/
def CoupledFlow.chosenHistory (F : CoupledFlow H N E) : ClockHistories N :=
  Classical.choose (coupled_assembly_unique F)

/-- 02.12: the selected history pair is native for its own causal
response. This is derived from finite assembly under the full CoupledFlow
assumptions, and is not a supplied consistency premise. The physical flow
is for constant additive drivers. -/
theorem coupled_chosen_history_spec (F : CoupledFlow H N E) :
    ∀ c, (F.chosenHistory c).val = nativeActionHistory (F.schedule F.chosenHistory c) := by
  exact (Classical.choose_spec (coupled_assembly_unique F)).1

/-- 02.12, B3: the uniquely assembled whole native history pair is
measurable. Parameters are arbitrary measurable data; pauses and native
histories observed on prescribed responses are jointly measurable. The first
iteration reaching H is selected measurably, its complete records are proved,
and coupled uniqueness identifies every choice with that selection. No
measurable coupled solution or termination index is assumed. The outstanding
physical application is to prove the prescribed-response parameter map from
primitive data; the intended stochastic class has constant additive loading. -/
theorem coupled_chosen_history_measurable (F : Ω → CoupledFlow H N E)
    (hpause : ∀ c, Measurable (fun z ↦ (F z).pause c))
    (hrecords : ∀ c, Measurable (fun p : Ω × ClockHistories N ↦
      nativeActionHistory ((F p.1).schedule p.2 c))) :
    Measurable (fun z ↦ (F z).chosenHistory) := by
  have hit := coupled_iterate_measurable F hpause hrecords
  have hm := Measurable.find
    (fun j ↦ (coupled_step_measurable F hpause hrecords _ (hit j)).1)
    (fun j ↦ measurableSet_eq_fun (hit j).2.2 (measurable_const (a := H)))
    (fun z ↦ coupled_horizon_exists (F z))
  convert hm using 1
  funext z
  symm
  exact coupled_history_unique (F z) _ _
    (coupled_horizon_step_complete _ (Nat.find_spec (coupled_horizon_exists (F z))))
    (coupled_chosen_history_spec (F z))

/-- 02.12, B3: the assembled continuous path is measurable whenever
the prescribed-response path map is jointly measurable, pauses are measurable,
and the native observations on those prescribed responses are jointly
measurable. The latter observations can be supplied by the previously proved
native guard/score kernels. Coupled history selection is proved here, not a
premise. This is a conditional B3 theorem, not a proof of physical solver
measurability from primitive data, and its physical use is constant additive. -/
theorem coupled_chosen_path_measurable (F : Ω → CoupledFlow H N E)
    (hpause : ∀ c, Measurable (fun z ↦ (F z).pause c))
    (hrecords : ∀ c, Measurable (fun p : Ω × ClockHistories N ↦
      nativeActionHistory ((F p.1).schedule p.2 c)))
    (hresponse : Measurable (fun p : Ω × ClockHistories N ↦ (F p.1).path p.2)) :
    Measurable (fun z ↦ (F z).path (F z).chosenHistory) := by
  exact hresponse.comp (measurable_id.prodMk
    (coupled_chosen_history_measurable F hpause hrecords))

end
end MindFormal
