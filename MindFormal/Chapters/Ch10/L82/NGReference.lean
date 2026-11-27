import MindFormal.Chapters.Ch10.L82.NGFirstRecord
import MindFormal.Run.LearningReference
import MindFormal.Run.NativeWriterKernel

set_option linter.style.header false
set_option linter.style.whitespace false

/-! A complete native deterministic reference, constructed by the saved
coupled solver. All writers, value coordinates, focus pulses and action
returns move. The reference is not an externally supplied terminal curve. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal

def coupledReference (ε : ℝ) (hε : 0 < ε)
    (teachingEnd checkingEnd duration : ℝ) : PhysicalGlobalData 6 2 Unit Unit where
  data := (mind ε hε).drift
  regular := canonicalPresence_regular_of_primitives _ (admission ε hε).regular
    (admission ε hε).presence_derivative_lipschitz
  rate_nonneg := fun _ ↦ by change (0:ℝ) ≤ 1; norm_num
  start := start
  driver := 0
  driver_zero := rfl
  driver_trace := fun _ _ _ ↦ rfl
  read := input ε teachingEnd checkingEnd duration
  measurable := fun h _ ↦ (input_measurable ε teachingEnd checkingEnd duration).comp
    ((measurable_id.max measurable_const).prodMk measurable_const)
  nonnegative := fun _ _ _ _ i ↦ (input_bounds hε.le _ _ _ _ _ i).1
  bounded := fun _ _ _ _ ↦ ⟨1+ε,by linarith,fun _ _ ↦ input_norm hε.le _ _ _ _ _⟩
  pause := (mind ε hε).pause
  pause_pos := (admission ε hε).pause_positive
  reads := (mind ε hε).reads

/-- Input and mode are extracted from the already constructed joint
native solution. No matching of an actual noisy mode is assumed. -/
def reference (ε : ℝ) (hε : 0 < ε) (teachingEnd checkingEnd duration : ℝ)
    (H : ℝ≥0) : LearningReference (mind ε hε).drift H :=
  let D := (coupledReference ε hε teachingEnd checkingEnd duration).toFinite H
  let h := D.coupledHistory
  let spec := physical_response_spec D h
  { start := start
    input := D.world.input (h false).val
    mode := historyPulse (D.pause true) (h true).val
    input_measurable := D.world.measurable _ (h false).property
    mode_measurable := historyPulse_measurable _ _
    input_nonnegative := fun t ht ↦ by
      simpa only [PhysicalWorld.input,max_eq_left ht.1] using
        D.world.nonnegative _ (h false).property t ht
    mode_binary := fun t _ i ↦ historyPulse_binary _ _ t i
    path := D.response h
    physical := spec.2.1
    integrable := spec.2.2.choose
    equation := spec.2.2.choose_spec }

theorem reference_initial (ε : ℝ) (hε : 0 < ε)
    (teachingEnd checkingEnd duration : ℝ) (H : ℝ≥0) :
    (reference ε hε teachingEnd checkingEnd duration H).path ⟨0,le_rfl,H.coe_nonneg⟩ =
      start.val := learningReference_initial _

theorem reference_state (ε : ℝ) (hε : 0 < ε)
    (teachingEnd checkingEnd duration : ℝ) (H : ℝ≥0) (t : HorizonTime (H:ℝ)) :
    (reference ε hε teachingEnd checkingEnd duration H).path t =
      (coupledReference ε hε teachingEnd checkingEnd duration).state t := by
  exact (Set.IccExtend_val H.property _ t).symm.trans
    (physicalGlobal_state_eq
      (coupledReference ε hε teachingEnd checkingEnd duration) H t t.property).symm

theorem reference_input (ε : ℝ) (hε : 0 < ε)
    (teachingEnd checkingEnd duration : ℝ) (H : ℝ≥0) (t : ℝ)
    (ht : t ∈ Icc 0 (H:ℝ)) :
    (reference ε hε teachingEnd checkingEnd duration H).input t =
      (coupledReference ε hε teachingEnd checkingEnd duration).input t :=
  (physicalGlobal_input_eq
    (coupledReference ε hε teachingEnd checkingEnd duration) H t ht).symm

theorem reference_mode (ε : ℝ) (hε : 0 < ε)
    (teachingEnd checkingEnd duration : ℝ) (H : ℝ≥0) (t : ℝ)
    (ht : t ∈ Icc 0 (H:ℝ)) :
    (reference ε hε teachingEnd checkingEnd duration H).mode t =
      (coupledReference ε hε teachingEnd checkingEnd duration).pulse t := by
  funext i
  exact (physicalGlobal_pulse_eq _ H t ht i).symm

theorem reference_initial_native (ε : ℝ) (hε : 0 < ε)
    (teachingEnd checkingEnd duration : ℝ) (H : ℝ≥0) (c : Bool) :
    (((coupledReference ε hε teachingEnd checkingEnd duration).native H c).search 0).event =
      some (0,checkPort) :=
  initial_native_check ε hε _ rfl rfl H c

theorem reference_later_native_none (ε : ℝ) (hε : 0 < ε)
    (teachingEnd checkingEnd duration : ℝ) (H : ℝ≥0) (hH : (H:ℝ)<1/5)
    (c : Bool) (k : ℕ) :
    (((coupledReference ε hε teachingEnd checkingEnd duration).native H c).search (k+1)).event =
      none :=
  short_native_none ε hε _ rfl rfl rfl H hH c k

/-- Every coordinate of this reference obeys the complete drift equation.
The zero here is reference innovation; the admitted experiment keeps its
strictly positive relation, activity and scalar value loadings. -/
theorem reference_coordinate (ε : ℝ) (hε : 0 < ε)
    (teachingEnd checkingEnd duration : ℝ) (t : ℝ) (ht : 0 ≤ t) (c : Coord) :
    let P := coupledReference ε hε teachingEnd checkingEnd duration
    P.state t c = start.val c+
      (∫ s in (0:ℝ)..t,assembledDrift P.data (P.input s) (P.pulse s) (P.state s) c)+
      (match c with | .inr (.inl i) => P.realPush t i | _ => 0) := by
  dsimp only
  have he := physicalGlobal_coordinate_equation
    (coupledReference ε hε teachingEnd checkingEnd duration) t ht c
  rw [physicalGlobal_state_zero] at he
  have hz : (coupledReference ε hε teachingEnd checkingEnd duration).driver t.toNNReal c=0 := rfl
  rw [hz,add_zero] at he
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩)) <;>
    simpa only [show (coupledReference ε hε teachingEnd checkingEnd duration).start=start
      from rfl] using he

end
end MindFormal.Logic.L82.NG1
