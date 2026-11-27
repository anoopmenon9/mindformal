/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.ReplayClock

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ContinuousMap A1067NativeFlowKernel
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal Topology

variable {N n p q m : ℕ} {H R : ℝ≥0}
  {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  {hI : HSInstanceAdmission I} {inp : Fin N}
  (C : PhaseCode I hI inp H R) (positive : ∀ c, 0 < I.pause c)

private abbrev ReplayCursor (H : ℝ≥0) (N n p q : ℕ) := ℝ≥0 × PhasePath H N n p q

private def replayPhase (l : Option (Fin N)) (P : PhasePath H N n p q) (a b : ℝ≥0)
    (z : ℝ) (w : WienerBank m) : PhasePath H N n p q :=
  pastePhase P (C.replay l (P (phaseTime H a)) z (phaseDrivers a w)) a b

private theorem measurable_replayPhase {X : Type*} [MeasurableSpace X]
    {l : X → Option (Fin N)} {P : X → PhasePath H N n p q} {a b : X → ℝ≥0}
    {z : X → ℝ} {w : X → WienerBank m} (hl : Measurable l) (hP : Measurable P)
    (ha : Measurable a) (hb : Measurable b) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun u ↦ replayPhase C (l u) (P u) (a u) (b u) (z u) (w u)) := by
  exact measurable_pastePhase hP (C.measurable_replay hl
    (continuous_eval.measurable.comp (hP.prodMk ((continuous_phaseTime H).measurable.comp ha)))
    hz (measurable_phaseDrivers ha hw)) ha hb

private def replayStep (r : ℝ≥0) (z : ℝ) (w : WienerBank m) (j : ℕ)
    (v : ReplayCursor H N n p q) : ReplayCursor H N n p q :=
  let idle := replayPhase C none v.2 v.1 H z w
  let s := phaseSlot I positive r idle true j
  let focus := phaseHit H s
  let release := min H (focus + (I.pause true).toNNReal)
  (release, replayPhase C (phaseLabel s) idle focus release z w)

private theorem measurable_replayStep {X : Type*} [MeasurableSpace X] (j : ℕ)
    {r : X → ℝ≥0} {z : X → ℝ} {w : X → WienerBank m} {v : X → ReplayCursor H N n p q}
    (hr : Measurable r) (hz : Measurable z) (hw : Measurable w) (hv : Measurable v) :
    Measurable (fun u ↦ replayStep C positive (r u) (z u) (w u) j (v u)) := by
  have hi := measurable_replayPhase C measurable_const hv.snd hv.fst measurable_const hz hw
    (l := fun _ ↦ none) (b := fun _ ↦ H)
  have hs := measurable_phaseSlot I positive hr hi true j
  have hf := (measurable_phaseHit H).comp hs
  have hH : Measurable (fun _ : X ↦ H) := measurable_const
  have he := hH.min (hf.add_const (I.pause true).toNNReal)
  exact he.prodMk (measurable_replayPhase C (measurable_phaseLabel.comp hs) hi hf he hz hw)

private def replayCursor (r : ℝ≥0) (enter : Option (Fin N)) (x : St N n p q) (z : ℝ)
    (w : WienerBank m) : ℕ → ReplayCursor H N n p q
  | 0 =>
    let d := min H r
    (d, replayPhase C enter (ContinuousMap.const _ x) 0 d z w)
  | j + 1 => replayStep C positive r z w j (replayCursor r enter x z w j)

/-- A localized Borel replay. The final iteration includes the idle segment
after the last possible IV selection. -/
def radiusReplay (r : ℝ≥0) (enter : Option (Fin N)) (x : St N n p q) (z : ℝ)
    (w : WienerBank m) : PhasePath H N n p q :=
  (replayCursor C positive r enter x z w (⌊(H : ℝ) / I.pause true⌋₊ + 2)).2

theorem measurable_radiusReplay {X : Type*} [MeasurableSpace X] {r : X → ℝ≥0}
    {enter : X → Option (Fin N)} {x : X → St N n p q} {z : X → ℝ}
    {w : X → WienerBank m} (hr : Measurable r) (he : Measurable enter)
    (hx : Measurable x) (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun u ↦ radiusReplay C positive (r u) (enter u) (x u) (z u) (w u)) := by
  have h (j : ℕ) :
      Measurable (fun u ↦ replayCursor C positive (r u) (enter u) (x u) (z u) (w u) j) := by
    induction j with
    | zero =>
      have hd := measurable_const.min hr (f := fun _ ↦ H)
      have hp : Measurable (fun u ↦ ContinuousMap.const (HorizonTime (H : ℝ)) (x u)) :=
        ContinuousMap.measurable_iff_eval.mpr fun _ ↦ hx
      exact hd.prodMk (measurable_replayPhase C he hp measurable_const hd hz hw)
    | succ j ih => exact measurable_replayStep C positive j hr hz hw ih
  exact (h _).snd

section Actual
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
  {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
  (E : NExp hB N n p q) (hmem : E.observed.member () = I)
  (floor : A674GeneralNoise.FloorOnly E)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (command : Ω → unitInterval) (hz : Measurable[F 0] command)
  (hin : ∀ t ω, E.observed.input t ω () =
    A1017BlankCoding.choiceInput inp I.sensed (command ω))

include hmem floor hnull hz hin in
private theorem radius_phase {a b : Ω → ℝ≥0}
    (ha : IsStoppingTime F (fun ω ↦ (a ω : WithTop ℝ≥0)))
    (hb : IsStoppingTime F (fun ω ↦ (b ω : WithTop ℝ≥0)))
    (hab : ∀ ω, a ω ≤ b ω) (hbH : ∀ ω, b ω ≤ H)
    (l : Ω → Option (Fin N)) (hl : Measurable[ha.measurableSpace] l)
    (hmode : ∀ ω t, a ω ≤ t → t < b ω → E.observed.rawMode t ω () = phaseMode (l ω)) :
    ∀ᵐ ω ∂μ, (∀ t ≤ H, ‖E.observed.path () t ω‖ < R) →
      ∀ s ≤ H, s ≤ b ω - a ω →
        C.replay (l ω) (E.observed.path () (a ω) ω) (command ω)
          (phaseDrivers (a ω) (originalDrivers μ B ω)) (phaseTime H s) =
        E.observed.path () (a ω + s) ω := by
  have hm : ∀ᵐ ω ∂μ, ∀ᵐ s : ℝ≥0 ∂(timeMeasure.restrict (Ioc 0 H)),
      s ≤ b ω - a ω → E.observed.rawMode (a ω + s) ω () = phaseMode (l ω) := by
    exact .of_forall fun ω ↦ by
      filter_upwards [ae_notMem_finite (finite_singleton (b ω - a ω)) (Ioc 0 H)]
        with s hs hle
      have hlt : s < b ω - a ω := lt_of_le_of_ne hle hs
      have hb : a ω + (b ω - a ω) = b ω := add_tsub_cancel_of_le (hab ω)
      have hlt' : a ω + s < a ω + (b ω - a ω) := by gcongr
      exact hmode ω (a ω + s) le_self_add (hb ▸ hlt')
  filter_upwards [C.agrees ha E hmem floor hnull (fun ω ↦ (hab ω).trans (hbH ω))
    command hz hin l hl hb hm] with ω h hr
  exact h (fun s hs ↦ hr _ (by
    have hle : a ω + s ≤ a ω + (b ω - a ω) := add_le_add le_rfl hs
    rw [add_tsub_cancel_of_le (hab ω)] at hle
    exact hle.trans (hbH ω)))

omit [F.IsRightContinuous] in
include hmem in
private theorem native_slot_eq (ω : Ω) (j : ℕ) :
    phaseSlot I positive (E.observed.release () ω true)
      (pathOn H (E.observed.path ()) (E.observed.continuous ()) ω) true j = fslot E H j ω := by
  subst I
  rfl

set_option maxHeartbeats 1400000 in
-- The induction uses both stopped phase comparisons and the closed native slot search.
include hmem floor hnull hz hin in
/-- A sufficiently large radius replays the entire actual physical path.
This determines all closed native records on the interval. -/
theorem radiusReplay_original (enter : Ω → Option (Fin N)) (he : Measurable[F 0] enter)
    (hpulse : ∀ ω i, E.observed.pulseRemaining () ω i =
      if enter ω = some i then E.observed.release () ω true else 0) :
    ∀ᵐ ω ∂μ, (∀ t ≤ H, ‖E.observed.path () t ω‖ < R) →
      radiusReplay C positive (E.observed.release () ω true) (enter ω) (E.observed.path () 0 ω)
        (command ω) (originalDrivers μ B ω) =
      pathOn H (E.observed.path ()) (E.observed.continuous ()) ω := by
  let : NeZero N := ⟨by have := inp.isLt; omega⟩
  let start : Ω → ℝ≥0 := fun _ ↦ 0
  let release := nativeRelease E H
  let focus := nativeHit E H
  have hstart := isStoppingTime_const F (0 : ℝ≥0)
  have henter : Measurable[hstart.measurableSpace] enter := by
    rwa [IsStoppingTime.measurableSpace_const]
  have h₀ := radius_phase C E hmem floor hnull command hz hin
    (a := start) (b := release 0) hstart (nativeRelease_stopping E H 0) (fun _ ↦ zero_le)
    (nativeRelease_le E H 0) enter henter (fun ω _ _ hb ↦ native_enterMode E H hpulse ω hb)
  have hi (j : ℕ) := radius_phase C E hmem floor hnull command hz hin
    (nativeRelease_stopping E H j) (nativeHit_stopping E H j)
    (nativeRelease_before E H j) (nativeHit_le E H j) (fun _ ↦ none) measurable_const
    (fun ω _ ha hb ↦ native_idleMode E H hpulse ω j ha hb)
  have hh (j : ℕ) := radius_phase C E hmem floor hnull command hz hin
    (nativeHit_stopping E H j) (nativeRelease_stopping E H (j + 1))
    (nativeRelease_after E H j) (nativeRelease_le E H (j + 1)) (nativeLabel E H j)
    (nativeLabel_known E H j) (fun ω _ ha hb ↦ native_hotMode E H hpulse ω j ha hb)
  filter_upwards [h₀, ae_all_iff.mpr hi, ae_all_iff.mpr hh] with ω h₀ hi hh hR
  let X := fun t ↦ E.observed.path () t ω
  let z : ℝ := command ω
  let w := originalDrivers μ B ω
  let r := E.observed.release () ω true
  let cur := replayCursor C positive r (enter ω) (X 0) z w
  have hcur : ∀ j, (cur j).1 = release j ω ∧
      ∀ t ≤ release j ω, (cur j).2 (phaseTime H t) = X t := by
    intro j
    induction j with
    | zero =>
      refine ⟨rfl, fun t ht ↦ ?_⟩
      change replayPhase C (enter ω) (ContinuousMap.const _ (X 0)) 0 (release 0 ω) z w
        (phaseTime H t) = X t
      apply pastePhase_agrees le_rfl
      · intro s hs
        rw [le_antisymm hs zero_le]
        rfl
      · simpa only [start, zero_add, tsub_zero, ContinuousMap.const_apply] using h₀ hR
      · exact ht.trans (nativeRelease_le E H 0 ω)
      · exact ht
    | succ j ih =>
      let P := (cur j).2
      let a := release j ω
      let b := focus j ω
      let d := release (j + 1) ω
      let idle := replayPhase C none P a H z w
      have him : ∀ t ≤ b, idle (phaseTime H t) = X t := by
        intro t ht
        unfold idle replayPhase
        rw [ih.2 a le_rfl]
        exact pastePhase_agrees (nativeHit_le E H j ω) ih.2 (hi j hR)
          (ht.trans (nativeHit_le E H j ω)) ht
      have hs : phaseSlot I positive r idle true j = fslot E H j ω := by
        have he := native_slot_eq (H := H) positive E hmem ω j
        rw [← he]
        apply phaseSlot_agrees
        intro t ht
        rw [he] at ht
        change (t : ℝ).toNNReal ≤ b at ht
        have he := him _ ht
        rw [phaseTime_of_horizon] at he
        exact he
      have hhot : ∀ t ≤ d,
          replayPhase C (nativeLabel E H j ω) idle b d z w (phaseTime H t) = X t := by
        intro t ht
        unfold replayPhase
        rw [him b le_rfl]
        exact pastePhase_agrees le_rfl him (hh j hR)
          (ht.trans (nativeRelease_le E H (j + 1) ω)) ht
      have hn : cur (j + 1) = (d, replayPhase C (nativeLabel E H j ω) idle b d z w) := by
        change replayStep C positive r z w j (cur j) = _
        unfold replayStep
        rw [ih.1]
        change (_, _) = _
        rw [hs]
        have hd : d = min H (b + (I.pause true).toNNReal) := by
          change min H (b + ((E.observed.member ()).pause true).toNNReal) = _
          rw [hmem]
        rw [hd]
        rfl
      exact ⟨congrArg Prod.fst hn, fun t ht ↦ by rw [hn]; exact hhot t ht⟩
  let j := ⌊(H : ℝ) / I.pause true⌋₊ + 1
  have hj : ⌊(H : ℝ) / (E.observed.member ()).pause true⌋₊ < j := by
    rw [hmem]
    exact Nat.lt_succ_self _
  have hH : release (j + 1) ω = H :=
    le_antisymm (nativeRelease_le E H (j + 1) ω)
      ((nativeHit_cap E H j ω hj).symm ▸ nativeRelease_after E H j ω)
  apply ContinuousMap.ext
  intro t
  have ht : (t : ℝ).toNNReal ≤ H := horizon_toNNReal_le t
  have he := (hcur (j + 1)).2 (t : ℝ).toNNReal (hH.symm ▸ ht)
  rw [phaseTime_of_horizon] at he
  exact he

end Actual
end
end MindFormal.A1553NativeStopping
