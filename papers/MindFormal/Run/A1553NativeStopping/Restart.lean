/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.CutRead

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld A699Shared A1067NativeFlowKernel
  A1017BlankCoding
open scoped NNReal Topology

variable {N n p q m M : ℕ} {H : ℝ≥0}
  {I : EquationInstance N n (Fin p) (Fin q) (Fin m)}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ F B)

/-- The actual preparation and constant receipt, on the original ground.
These fields specify the initial physical state and clocks, not the subsequent
path, its stopping law, or any conditional identity. -/
structure NativePreparation (inp : Fin N) where
  E : NExp hB N n p q
  start : Ω → LiveStart H N n p q
  known : Measurable[F 0] start
  member : E.observed.member () = I
  floor : A674GeneralNoise.FloorOnly E
  path_zero : ∀ᵐ ω ∂μ, E.observed.path () 0 ω = (start ω).1.val.2.1
  input : ∀ t ω, E.observed.input t ω () = choiceInput inp I.sensed (start ω).2
  release : ∀ ω c, E.observed.release () ω c =
    if c then focusDebt (I.pause true) (start ω).1.val.2.2 else 0
  pulse : ∀ ω, E.observed.pulseRemaining () ω = focusPulse (I.pause true) (start ω).1.val.2.2

variable [F.IsRightContinuous] (hI : HSInstanceAdmission I) (inp : Fin N)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)

namespace NativePreparation

/-- Realize any measurable entering preparation via the native global solver. -/
def realize (x : Ω → LiveStart H N n p q) (hx : Measurable[F 0] x) :
    NativePreparation (H := H) (I := I) hB inp where
  E := enteringRun I hI inp (fun ω ↦ (x ω).1.val) (fun ω ↦ (x ω).2)
    (measurable_subtype_coe.comp hx.fst) hx.snd hB hnull
  start := x
  known := hx
  member := rfl
  floor := enteringRun_floor _ _ _ _ _ _ _ _ _
  path_zero := enteringRun_start _ _ _ _ _ _ _ _ _
  input := enteringRun_input _ _ _ _ _ _ _ _ _
  release := fun _ _ ↦ rfl
  pulse := fun _ ↦ rfl

variable (A : NativePreparation (H := H) (I := I) hB inp) (mark : Fin N → Fin M)

include hnull in
/-- On the original samples all closed records and the physical path equal
their Borel replay, even for random preparations and commands. -/
theorem replay_actual :
    (fun ω ↦ replayView hI inp (A.start ω) (originalDrivers μ B ω)) =ᵐ[μ]
      actualView A.E := by
  filter_upwards [replayView_actual A.E A.start A.known hI inp A.member A.floor hnull
    A.input A.path_zero (fun ω ↦ A.release ω true) A.pulse] with ω hω
  exact hω (A.release ω false)

/-- The complete stopped trajectory with its calendar record and residual duration. -/
abbrev StoppedRead (H : ℝ≥0) (N n p q M : ℕ) :=
  (ℝ × ChoiceRecord M H) × (ℝ≥0 → NativeState H N n p q M)

def familyRead (v : NativeState H N n p q M × WienerBank m) :
    StoppedRead H N n p q M :=
  let P := nativeFamily (H := H) hI inp mark
  ((P.duration v, P.record v), fun s ↦ P.state (v,s))

theorem measurable_familyRead : Measurable (familyRead (H := H) hI inp mark) := by
  apply Measurable.prodMk
  · exact (nativeFamily hI inp mark).duration_measurable.prodMk
      (nativeFamily hI inp mark).record_measurable
  · exact Measurable.of_eval (fun s ↦ (nativeFamily hI inp mark).state_measurable.comp
      (measurable_id.prodMk measurable_const))

def actualReadAt (τ : Ω → ℝ≥0) (ω : Ω) :
    StoppedRead H N n p q M :=
  (((actualDuration A.E A.start ω - τ ω : ℝ≥0), actualRecord A.E A.start mark ω),
    fun s ↦ actualState A.E A.start mark (τ ω + s) ω)

variable {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω ↦ (τ ω : WithTop ℝ≥0)))

include hnull hτ in
/-- Exact path and record alignment at each bounded original stopping time.
The construction uses the original elapsed noises and strictly preceding
focus history, so it also covers cuts made at native resets. -/
theorem readAt_eq (K : ℝ≥0) (hK : ∀ ω, τ ω ≤ K) :
    actualReadAt (hB := hB) (inp := inp) A mark τ =ᵐ[μ]
      fun ω ↦ familyRead hI inp mark
        (actualState A.E A.start mark (τ ω) ω, phaseDrivers (τ ω) (originalDrivers μ B ω)) := by
  let E := A.E
  let x := A.start
  let y := liveAtCut E x τ
  have hin : ∀ t ω, E.observed.input t ω () =
      choiceInput inp (E.observed.member ()).sensed (x ω).2 :=
    fun t ω ↦ A.member.symm ▸ A.input t ω
  let C := cutExperiment E x hτ K hK inp A.known hin
  have hy : Measurable[cutFiltration hτ 0] y := by
    rw [cutFiltration_zero]
    exact liveAtCut_known E x hτ A.known
  have hstart : ∀ᵐ ω ∂μ, C.observed.path () 0 ω = (y ω).1.val.2.1 := by
    filter_upwards [E.observed.physical] with ω hp
    change E.observed.path () (τ ω + 0) ω =
      (physicalRetract (E.observed.path () (τ ω) ω)).val
    rw [add_zero, physicalRetract_of_physical (hp () (τ ω))]
  have hinput : ∀ t ω, C.observed.input t ω () = choiceInput inp I.sensed (y ω).2 :=
    fun t ω ↦ A.input (τ ω + t) ω
  have sched (ω : Ω) := cutMemory_decode E x A.member A.release A.pulse inp (τ := τ) ω
  have hr (ω : Ω) : C.observed.release () ω true = focusDebt (I.pause true) (y ω).1.val.2.2 :=
    (sched ω).1
  have hp (ω : Ω) : C.observed.pulseRemaining () ω = focusPulse (I.pause true) (y ω).1.val.2.2 :=
    (sched ω).2
  have he := replayView_actual C y hy hI inp A.member
    (cutConstantExperiment_floor _ _ _ _ _ _ _ _ A.floor) (cut_null hτ hnull) hinput hstart hr hp
  filter_upwards [he, originalDrivers_at_cut (hB := hB) hτ] with ω he hw
  let t := τ ω
  by_cases ht : t < actualDuration E x ω
  · have hc := he (cutV_unset (τ := τ) E x ω ht (A.release ω false))
    have hY := liveAtCut_actual (τ := τ) E x mark ω ht
    have ⟨hd, hrec⟩ := cut_duration_record E x mark hτ K hK inp A.known hin ω ht
    change actualDuration C y ω = actualDuration E x ω - t at hd
    change actualRecord C y mark ω = actualRecord E x mark ω at hrec
    unfold actualReadAt familyRead
    rw [hY, ← hw]
    change ((((actualDuration E x ω - t : ℝ≥0) : ℝ), actualRecord E x mark ω),
      fun s ↦ actualState E x mark (t+s) ω) =
        (((viewDuration (y ω) (replayView hI inp (y ω)
            (originalDrivers μ (cutBrownian B τ) ω)) : ℝ),
          viewRecord mark (y ω) (replayView hI inp (y ω)
            (originalDrivers μ (cutBrownian B τ) ω))),
          fun s : ℝ≥0 ↦ viewState mark (y ω) (replayView hI inp (y ω)
            (originalDrivers μ (cutBrownian B τ) ω)) (s : ℝ).toNNReal)
    rw [hc]
    exact Prod.ext (Prod.ext (congrArg NNReal.toReal hd.symm) hrec.symm)
      (funext fun s ↦ by
        change actualState E x mark (t+s) ω =
          viewState mark (y ω) (actualView C ω) ((s : ℝ).toNNReal)
        rw [Real.toNNReal_coe, ← actualState_view C]
        exact (cut_state E x mark hτ K hK inp A.known hin ω s ht).symm)
  · have hstop (s : ℝ≥0) (hs : actualDuration E x ω ≤ s) :
        actualState E x mark s ω = .inr (actualRecord E x mark ω) := by
      rw [actualState_view, viewState]
      change (if s < actualDuration E x ω then _ else
        (Sum.inr (actualRecord E x mark ω) : NativeState H N n p q M)) = _
      exact ite_eq_right (not_lt_of_ge hs)
    unfold actualReadAt familyRead
    rw [hstop t (le_of_not_gt ht), tsub_eq_zero_of_le (le_of_not_gt ht)]
    refine Prod.ext rfl (funext fun s ↦ ?_)
    exact hstop (t+s) ((le_of_not_gt ht).trans le_self_add)

include hB in
omit [F.IsRightContinuous] in
theorem phaseDrivers_future :
    (fun ω ↦ phaseDrivers (τ ω) (originalDrivers μ B ω)) =ᵐ[μ]
      BrownianFiltration.continuousFuture B τ := by
  filter_upwards [originalDrivers_eq hB] with ω hw
  funext j
  have he : originalDrivers μ B ω j = BrownianFiltration.continuousSources B ω j :=
    ContinuousMap.ext fun t ↦ congrFun (congrFun hw j) t
  simp [phaseDrivers, BrownianFiltration.continuousFuture, he]

include hnull in
omit [F.IsRightContinuous] in
/-- Conditional averaging uses the whole bank of original innovations
independent of the whole original stopped filtration. -/
theorem condExp_restart (g : BoundedBorel (NativeState H N n p q M × WienerBank m)) :
    μ[fun ω ↦ g.val (actualState A.E A.start mark (τ ω) ω,
        phaseDrivers (τ ω) (originalDrivers μ B ω)) | hτ.measurableSpace] =ᵐ[μ]
      fun ω ↦ ∫ w, g.val (actualState A.E A.start mark (τ ω) ω,w) ∂wienerBankLaw m := by
  have hX := actualState_atCut A.E A.start mark A.known hτ
  obtain ⟨D, hD⟩ := g.property.2
  have hg : Measurable (fun ω ↦ g.val
      (actualState A.E A.start mark (τ ω) ω, BrownianFiltration.continuousFuture B τ ω)) :=
    g.property.1.comp ((hX.mono hτ.measurableSpace_le le_rfl).prodMk
      (hB.continuousFuture_measurable hnull hτ))
  have hi : Integrable _ μ := (integrable_const (D : ℝ)).mono' hg.aestronglyMeasurable
    (.of_forall fun _ ↦ hD _)
  have hl : μ.map (BrownianFiltration.continuousSources B) = wienerBankLaw m := by
    rw [← originalDrivers_law hB hnull]
    apply Measure.map_congr
    filter_upwards [originalDrivers_eq hB] with ω hw
    exact funext fun j ↦ ContinuousMap.ext fun t ↦ (congrFun (congrFun hw j) t).symm
  have he : (fun ω ↦ g.val (actualState A.E A.start mark (τ ω) ω,
      phaseDrivers (τ ω) (originalDrivers μ B ω))) =ᵐ[μ]
        fun ω ↦ g.val (actualState A.E A.start mark (τ ω) ω,
          BrownianFiltration.continuousFuture B τ ω) :=
    (phaseDrivers_future (τ := τ) hB).mono fun ω hw ↦
      congrArg (fun w ↦ g.val (actualState A.E A.start mark (τ ω) ω,w)) hw
  refine (condExp_congr_ae (m := hτ.measurableSpace) he).trans ?_
  rw [← hl]
  exact hB.condExp_continuousFuture hnull hτ hX g.property.1 hi

include hnull in
/-- Strong Markov for the actual stopped path, elapsed duration and grouped
calendar record, at every bounded stopping time of the original filtration. -/
theorem stopped_strongMarkov (K : ℝ≥0) (hK : ∀ ω, τ ω ≤ K)
    (g : BoundedBorel (StoppedRead H N n p q M)) :
    μ[fun ω ↦ g.val (actualReadAt (hB := hB) (inp := inp) A mark τ ω) | hτ.measurableSpace] =ᵐ[μ]
      fun ω ↦ ∫ w, g.val (familyRead hI inp mark
        (actualState A.E A.start mark (τ ω) ω,w)) ∂wienerBankLaw m := by
  let f : BoundedBorel (NativeState H N n p q M × WienerBank m) :=
    ⟨g.val ∘ familyRead hI inp mark, g.property.1.comp (measurable_familyRead _ _ _),
      by obtain ⟨D,hD⟩ := g.property.2; exact ⟨D, fun v ↦ hD _⟩⟩
  exact (condExp_congr_ae ((readAt_eq hB hI inp hnull A mark hτ K hK).mono
    fun ω he ↦ congrArg g.val he)).trans (condExp_restart hB inp hnull A mark hτ f)

end NativePreparation
end
end MindFormal.A1553NativeStopping
