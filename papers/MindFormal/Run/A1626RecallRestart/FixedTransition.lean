/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1626RecallRestart.FixedPath
import MindFormal.Run.A1626RecallRestart.FixedMemory
import MindFormal.Run.A1626RecallRestart.StateKernel
import MindFormal.Run.A1553NativeStopping.Wiener

set_option linter.style.header false
set_option maxSynthPendingDepth 8

namespace MindFormal.A1626RecallRestart.Fixed
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld A699Shared A759CompleteRestart
  A764RetentionMonotone A784CutWellPosed A1067NativeFlowKernel A1553NativeStopping
open scoped NNReal Topology

variable {N n p q m : ℕ} {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  (hI : HSInstanceAdmission I) (anchor : Fin N) (u : Receipt N) (H : ℝ≥0)

/-- Fix the onset to its entering physical state on every Wiener code. -/
def curve (z : State N n p q) (w : WienerBank m) : PhasePath H N n p q :=
  let P := fixedPath hI anchor u H (focusDebt (I.pause true) z.2.1) (memoryLabel z.2.1) z.1 w
  P + ContinuousMap.const _ (z.1 - P (phaseTime H 0))

theorem curve_start (z : State N n p q) (w : WienerBank m) :
    curve hI anchor u H z w (phaseTime H 0) = z.1 := by simp [curve]

theorem measurable_curve {X : Type*} [MeasurableSpace X] {z : X → State N n p q}
    {w : X → WienerBank m} (hz : Measurable z) (hw : Measurable w) :
    Measurable fun x ↦ curve hI anchor u H (z x) (w x) := by
  have hp := measurable_fixedPath hI anchor u H
    ((measurable_focusDebt (I.pause true)).comp hz.snd.fst)
    (measurable_memoryLabel.comp hz.snd.fst) hz.fst hw
  exact ContinuousMap.measurable_iff_eval.mpr fun t ↦
    ((continuous_eval_const t).measurable.comp hp).add
      (hz.fst.sub ((continuous_eval_const _).measurable.comp hp))

/-- The entire learning path and the complete end state from the same fresh Wiener paths. -/
def response (zw : State N n p q × WienerBank m) : PhasePath H N n p q × State N n p q :=
  let z := zw.1
  let P := curve hI anchor u H z zw.2
  let r b := focusDebt (I.pause b) (memoryMark anchor z.2 b)
  let records := carriedPathRecord I.reads I.pause hI.pause_positive r H.coe_nonneg P
  (P, if H = 0 then z else (P (phaseTime H H), finishMemory anchor z.2 H records))

theorem measurable_response : Measurable (response hI anchor u H) := by
  have hP := measurable_curve hI anchor u H (X := State N n p q × WienerBank m)
    measurable_fst measurable_snd
  refine hP.prodMk ?_
  by_cases h : H = 0
  · simpa only [response, h, ite_true] using (measurable_fst (α := State N n p q)
      (β := WienerBank m))
  simp only [h, ite_false]
  refine ((continuous_eval_const _).measurable.comp hP).prodMk ?_
  have hr := Measurable.of_eval (fun b ↦ (measurable_focusDebt (I.pause b)).comp
    ((measurable_memoryMark anchor b).comp
      (measurable_fst (α := State N n p q) (β := WienerBank m)).snd))
  have hh (b : Bool) := measurable_carriedPathRecord I.reads I.pause hI.pause_positive
    H.coe_nonneg _ hr hP b
  exact (measurable_advanceMemory measurable_fst.snd.fst measurable_const
    (actionPast_measurable.comp (measurable_const.prodMk (hh true)))).prodMk
    (measurable_ageOnly.comp (measurable_advanceMemory
      ((measurable_labelAge anchor).comp measurable_fst.snd.snd) measurable_const
      (actionPast_measurable.comp (measurable_const.prodMk (hh false)))))

/-- A single state kernel for this mind, receipt and duration, for every entering law and cut. -/
def segment : Kernel (State N n p q) (PhasePath H N n p q × State N n p q) :=
  respond (Kernel.const _ (wienerBankLaw m)) (response hI anchor u H)

instance segment_markov : IsMarkovKernel (segment hI anchor u H) :=
  respond_markov _ (measurable_response ..)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  (E : NExp hB N n p q)

/-- Fixed on the half-open input stretch. The closed physical path includes the switch point. -/
structure Prescribed (c H : ℝ≥0) (u : Receipt N) : Prop where
  sensed : ∀ i, i ∉ (E.observed.member ()).sensed → u.val i = 0
  actual : ∀ᵐ ω ∂μ, ∀ t < H, E.observed.input (c + t) ω () = u.val

def cutPath (c H : ℝ≥0) (ω : Ω) : PhasePath H N n p q :=
  pathOn H ((elapsed E c).observed.path ()) ((elapsed E c).observed.continuous ()) ω

theorem cutPath_eval (c H : ℝ≥0) (ω : Ω) {t : ℝ≥0} (ht : t ≤ H) :
    cutPath E c H ω (phaseTime H t) = E.observed.path () (c + t) ω := by
  change E.observed.path () (c + ((phaseTime H t : HorizonTime (H : ℝ)) : ℝ).toNNReal) ω = _
  rw [phaseTime_toNNReal ht]

theorem measurable_cutPath (c H : ℝ≥0) : Measurable (cutPath E c H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((E.observed.adapted () (c + (t : ℝ).toNNReal)).measurable).mono (F.le _) le_rfl

variable [F.IsRightContinuous] {E anchor u H}
  (P : Preparation E anchor) (hmem : E.observed.member () = I)
  (floor : A674GeneralNoise.FloorOnly E) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (c : ℝ≥0) (hu : Prescribed E c H u)

include P hmem floor hnull hu in
theorem curve_original :
    (fun ω ↦ curve hI anchor u H (stateAt P c ω)
      (originalDrivers μ (cutBrownian B (fun _ ↦ c)) ω)) =ᵐ[μ] cutPath E c H := by
  let Ec := elapsed E c
  let hc := const_stopping (ℱ := F) c
  have hn := cut_null hc hnull
  let v : GroupInput Unit (fun _ ↦ N) := fun _ ↦ u.val
  have hv : Admissible (fun a ↦ (Ec.observed.member a).sensed) (fun _ ↦ v) :=
    ⟨measurable_const, fun _ ↦ ⟨‖v‖, norm_nonneg _, fun _ _ ↦ le_rfl⟩,
      fun _ _ ↦ u.property, fun _ a i hi ↦ by cases a; exact hu.sensed i hi⟩
  have hin : ∀ᵐ ω ∂μ, ∀ t < H, Ec.observed.input t ω = v :=
    hu.actual.mono fun ω hw t ht ↦ funext fun a ↦ by cases a; exact hw t ht
  have hf : A674GeneralNoise.FloorOnly Ec :=
    ⟨floor.activity, floor.upper, floor.links, floor.values⟩
  let G := programRun hn Ec hv
  have hg : A674GeneralNoise.FloorOnly G := runOf_floorOnly hn _ _ (programBound_spec hv)
  have he : ∀ t ω, G.observed.input t ω () = u.val :=
    fun t ω ↦ congrFun (G.receipts.actual t ω) ()
  have hr (ω) : G.observed.release () ω true = focusDebt (I.pause true) (stateAt P c ω).2.1 := by
    rw [← hmem]
    exact release_at P c ω true
  have hp (ω) (i : Fin N) : G.observed.pulseRemaining () ω i =
      if memoryLabel (stateAt P c ω).2.1 = some i then G.observed.release () ω true else 0 := by
    change Ec.observed.pulseRemaining () ω i = _
    rw [hr, show Ec.observed.pulseRemaining () ω = _ from pulse_at P c ω, hmem, focusPulse_eq]
  have hlabel := measurable_memoryLabel.comp (state_known P c).snd.fst
  have hm : Measurable[cutFiltration hc 0] (fun ω ↦ memoryLabel (stateAt P c ω).2.1) := by
    rwa [cutFiltration_zero, IsStoppingTime.measurableSpace_const]
  have hw := fixedPath_original hI anchor u H G hmem hg hn he _ hm hp
  filter_upwards [hw, prescribed_paths Ec hv hn hf H hin] with ω hw hpath
  have hs : G.observed.path () 0 ω = (stateAt P c ω).1 := by
    rw [← hpath () 0 zero_le]
    change E.observed.path () (c + 0) ω = _
    rw [add_zero]
    rfl
  have hvw : pathOn H (G.observed.path ()) (G.observed.continuous ()) ω = cutPath E c H ω :=
    ContinuousMap.ext fun t ↦ (hpath () (t : ℝ).toNNReal (horizon_toNNReal_le t)).symm
  change fixedPath hI anchor u H _ _ _ _ = _ at hw
  rw [hr, hs, hvw] at hw
  dsimp only [curve]
  rw [hw, cutPath_eval E c H ω zero_le, add_zero]
  change cutPath E c H ω + ContinuousMap.const _ ((stateAt P c ω).1 - (stateAt P c ω).1) = _
  simp

include P hmem floor hnull hu in
theorem response_original :
    (fun ω ↦ response hI anchor u H (stateAt P c ω,
        originalDrivers μ (cutBrownian B (fun _ ↦ c)) ω)) =ᵐ[μ]
      fun ω ↦ (cutPath E c H ω, stateAt P (c + H) ω) := by
  filter_upwards [curve_original hI P hmem floor hnull c hu] with ω hc
  refine Prod.ext hc ?_
  simp only [response, hc]
  by_cases h : H = 0
  · simp [h]
  rw [ite_eq_right h, cutPath_eval E c H ω le_rfl]
  refine Prod.ext rfl ?_
  have hr : (fun b ↦ focusDebt (I.pause b) (memoryMark anchor (stateAt P c ω).2 b)) =
      (elapsed E c).observed.release () ω := funext fun b ↦
    hmem ▸ (release_at P c ω b).symm
  rw [hr]
  subst I
  exact finish_actual P c H ω

end
end MindFormal.A1626RecallRestart.Fixed
