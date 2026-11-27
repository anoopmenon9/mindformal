import MindFormal.Example.A891RecordCoexistence.NativeProgram
import MindFormal.Example.A891RecordCoexistence.NativeReports
import MindFormal.Run.A891RecordCoexistence.ActualReports

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A891RecordCoexistence.Native
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionSharedEvidence A630NativeMargins
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A literal finite timed-act read. Every absent or unrelated mark maps
to `none`; no successful path restriction is used in the definition. -/
def decodeSlot (s : ActionSlot (Fin 1)) : Option Bool :=
  if s.2 = Sum.inl 0 then
    if s.1 < Timing.cut then some true else some false
  else none

theorem measurable_decodeSlot : Measurable decodeSlot :=
  (measurable_const.ite (measurableSet_lt measurable_fst measurable_const)
    measurable_const).ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const

theorem decode_latency (b : Bool) :
    decodeSlot (Timing.latency b,Sum.inl 0) = some b := by
  simp only [decodeSlot, ite_true]
  split_ifs with h
  · have hh := Timing.decode b
    rw [ite_eq_left h] at hh
    exact congrArg some hh
  · have hh := Timing.decode b
    rw [ite_eq_right h] at hh
    exact congrArg some hh

abbrev CompleteRecord := OfferRecord (Fin 3) (fun _ ↦ 1) (fun _ ↦ 2)
  (fun _ ↦ Unit) (fun _ ↦ Unit) Unit

def encoded (o : CompleteRecord) : ReportWorld :=
  ((decodeSlot (o.2.2.1 1 2 false 0)).getD false,
    decodeSlot (o.2.2.1 1 0 false 0), decodeSlot (o.2.2.1 1 1 false 0))

theorem measurable_encoded : Measurable encoded := by
  have hm (a : Fin 3) : Measurable fun o : CompleteRecord ↦
      decodeSlot (o.2.2.1 1 a false 0) := measurable_decodeSlot.comp
    ((measurable_pi_apply 0).comp ((measurable_pi_apply false).comp
      ((measurable_pi_apply a).comp ((measurable_pi_apply 1).comp measurable_snd.snd.fst))))
  have hp := ((measurable_of_countable (fun q : Option Bool ↦ q.getD false)).comp (hm 2)).prodMk
    ((hm 0).prodMk (hm 1))
  let mp : MeasurableSpace (Bool × Option Bool × Option Bool) :=
    @Prod.instMeasurableSpace Bool (Option Bool × Option Bool) inferInstance
      (@Prod.instMeasurableSpace (Option Bool) (Option Bool) inferInstance inferInstance)
  have hi : @MeasurableSingletonClass (Bool × Option Bool × Option Bool) mp :=
    @Prod.instMeasurableSingletonClass Bool (Option Bool × Option Bool) _ _
      inferInstance (@Prod.instMeasurableSingletonClass (Option Bool) (Option Bool)
        _ _ inferInstance inferInstance)
  have hid : @Measurable (Bool × Option Bool × Option Bool) ReportWorld
      (@Prod.instMeasurableSpace Bool (Option Bool × Option Bool) inferInstance
        (@Prod.instMeasurableSpace (Option Bool) (Option Bool) inferInstance inferInstance))
      CompanionSharedEvidence.instMeasurableSpaceReportWorld id := by
    intro s _
    exact @Set.Countable.measurableSet _ mp hi _ (Set.to_countable _)
  exact hid.comp hp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {received : Ω → BinaryReception.World} {hr : Measurable[ℱ 0] received}
  {r : PrimitiveGroup.NativeContinuation (program μ ℱ received hr) hB}
  [ℱ.IsRightContinuous]

def instrument (L : r.Regulator) :
    FiniteInstrument (X := ReportWorld) (I := Bool) (completeProgram L).observed where
  entry := fun _ ↦ 0
  exit := fun _ ↦ 1
  entry_measurable := measurable_const
  exit_measurable := measurable_const
  entryBefore := true
  deadlineClosed := true
  encode := encoded
  encode_measurable := measurable_encoded
  partition := reportPartition
  retained := univ
  retains_positive := fun _ _ ↦ mem_univ _

/-- The total finite read is exactly the declared reception channel AE.
Preparation is the fixed physical start; III acquires the labels before
their derived native action times. Query writes and focus stay live.
Thus the complete preparation/acquisition/query/missing-report bill is zero. -/
theorem instrument_read (L : r.Regulator) :
    (instrument L).read =ᵐ[μ] fun ω ↦ completeReport (received ω) := by
  have hs : ∀ᵐ ω ∂μ, ∀ a, (completeProgram L).observed.path a 0 ω = start.val := r.initial
  have ha := complete_first_actions (completeProgram L) (fun _ ↦ rfl)
    (program_floor L) hs (fun ω a ↦ label (received ω) a)
    (fun t ω a ↦ program_input (r := r) t ω a 0) (fun _ _ _ ↦ rfl)
  filter_upwards [ha] with ω ha
  have slot (a : Fin 3) :
      ((completeProgram L).observed.offerRecord (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ ()) true true ω).2.2.1 1 a false 0 =
          (Timing.latency (label (received ω) a),Sum.inl 0) := by
    dsimp only [ObservedContinuation.offerRecord]
    have ht : offerTime 0 (1:WithTop ℝ≥0) (1:ℕ) = 1 := by
      norm_num [offerTime, clockStop]
    rw [ht, ha a]
    have hb := Timing.latency_bounds (label (received ω) a)
    simp only [encounterSlot, ite_true, slotTime]
    rw [ite_eq_left (by
      refine ⟨Or.inl hb.1, ?_⟩
      have hh : (Timing.latency (label (received ω) a)).toNNReal ≤ (1 : ℝ≥0) :=
        Real.toNNReal_le_iff_le_coe.mpr hb.2.le
      exact_mod_cast hh)]
    simp
  dsimp only [FiniteInstrument.read, instrument, Function.comp_apply]
  simp only [encoded, slot, decode_latency, Option.getD_some]
  simp [label, completeReport]

theorem instrument_law (L : r.Regulator) (C : BinaryReception)
    (law : μ.map received = C.law) : μ.map (instrument L).read = C.reportLaw := by
  rw [Measure.map_congr (instrument_read L)]
  rw [show (fun ω ↦ completeReport (received ω)) = completeReport ∘ received from rfl,
    ← Measure.map_map (measurable_of_countable completeReport)
      (hr.mono (ℱ.le 0) le_rfl), law]
  rfl

theorem instrument_focus (L : r.Regulator) :
    ∀ᵐ ω ∂μ, ∀ a, ((completeProgram L).observed.records 1 ω a true).val.val 0 =
      (0,Sum.inl 0) :=
  complete_first_focus (completeProgram L) (fun _ ↦ rfl) r.initial (fun _ _ _ ↦ rfl)

end
end MindFormal.A891RecordCoexistence.Native
