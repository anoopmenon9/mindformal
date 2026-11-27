/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindTag
import MindFormal.Run.A1626RecallRestart.Recall
import MindFormal.Run.A1626RecallRestart.StateKernel
import MindFormal.Run.A1626RecallRestart.FixedSchedule
set_option linter.style.header false
set_option linter.unusedFintypeInType false
set_option maxSynthPendingDepth 8

namespace MindFormal.A1626RecallRestart
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A759CompleteRestart A764RetentionMonotone
  A784CutWellPosed
open scoped NNReal

universe uZ uD uW

/-- Paper 2, Result 16 and Appendix B. In every actual complete native experiment the full
mind-and-world filtration gives the cut identity and the chronological recall product (40).
The test keeps paths strictly below threshold from onset through its endpoint. At zero length
success is the known onset indicator. Empty cut lists act by identity.

On the usual Brownian ground with the activity floor and unbounded signed coordinates, a
prescribed admissible constant input through a finite half-open stretch gives a Borel response
of the complete entering mind and its original Wiener increments under their actual joint law.
It recovers the closed path, both inclusive event records, the carried release times and live
focus pulse. For standard Borel world draws and outgoing memory, disintegrate the joint draws
at the carried state. This gives (B16.5) for all bounded measurable reads of the native record
and world memory exactly when past selection leaves the joint draw law at the state unchanged
and the outgoing memory is readable from those inputs up to a null set. With the updated
memory included in the world data the first condition alone is necessary and sufficient. -/
theorem result_P2_1_2_L1626 {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
    {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB) :
    (∀ (a : A) (i : Fin (N a)) (p ℓ : ℝ≥0) (α : ℝ), FullHistory E a i p ℓ α) ∧
    (∀ [ℱ.IsRightContinuous], (∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) →
      A674GeneralNoise.FloorOnly E → ∀ (c L : ℝ≥0) (v : GroupInput A N),
      Admissible (fun a ↦ (E.observed.member a).sensed) (fun _ ↦ v) →
      (∀ᵐ ω ∂μ, ∀ t < L, E.observed.input (c + t) ω = v) →
      (∀ᵐ ω ∂μ, ∀ j t, innovations μ B c ω j t = B j (c + t) ω - B j c ω) ∧
      (∀ ω, (stretchRecord (elapsed E c).observed L ω).2 = infoAt E.observed (c + L) ω) ∧
      (∃ R : MindsEntering A N n V Λ × SourcesC J → StretchRecord A N n V Λ, Measurable R ∧
        ∀ᵐ ω ∂μ, stretchRecord (elapsed E c).observed L ω =
          R (infoAt E.observed c ω, innovations μ B c ω)) ∧
      ∀ {Z : Type uZ} {D : Type uD} {W : Type uW} [MeasurableSpace Z]
        [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D] [MeasurableSpace W]
        [StandardBorelSpace W] [Nonempty W] (z : Ω → Z), Measurable[ℱ c] z →
        ∀ (world : Ω → D), Measurable world → ∀ (out : Ω → W), Measurable out →
        (StateKernelAt E c L z world out ↔
          Predictive (ℱ c) μ (carried E c z) (jointDraw μ B c world) ∧
          WorldReadable μ (fun ω ↦ (carried E c z ω, jointDraw μ B c world ω)) out) ∧
        (StateKernelAt E c L z (fun ω ↦ (world ω, out ω)) out ↔
          Predictive (ℱ c) μ (carried E c z) (jointDraw μ B c fun ω ↦ (world ω, out ω)))) := by
  refine ⟨full_history E, ?_⟩
  intro usual hnull floor c L v hv hin
  refine ⟨innovations_original (hB := hB) c, cut_endpoint E c L,
    cut_response E hnull floor c L hv hin, ?_⟩
  intro Z D W _ _ _ _ _ _ _ z hz world hd out hw
  exact ⟨stateKernel_iff E hnull floor c L hv hin z hz world hd out hw,
    complete_data_iff E hnull floor c L hv hin z hz world hd out hw⟩

open A1067NativeFlowKernel A760RecallComparison

/-- Paper 2, Result 16, (40) and Appendix B (B16.1), (B16.2), (B16.5).
The history and the delay each consist of finitely many positive stretches, with a constant
sensed input and switching time chosen in advance and realized on every run. The final test
presents only the sensed cue at a fixed level. The state consists of every native link,
activity, value and trace, the last attention label and its age, and the age of the last action.
At a known boundary these ages specify the event times, including after a pause has expired.

On the usual original Brownian ground with the native activity floor, a Borel function of that
state and fresh original increments runs the full equations for each constant receipt and
duration. The same transition works at every cut and for every entering law. Conditional on
the entire past, every bounded measurable end-state read has its transition value at the
entering state. The killed cue transition weights that read by strict survival throughout the
closed test. Onset awareness gives success one, and a zero-length test reads onset alone.
The recall probability is the initial state law applied to the chronological history and
delay factors and then to one minus the killed mass. Empty products act by identity. -/
@[clause "P2.1" 2]
theorem result_P2_1_2_L1654 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {N n p q m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
    [F.IsRightContinuous] {B : Fin m → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ F B}
    (E : NExp hB N n p q) (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (floor : A674GeneralNoise.FloorOnly E) (cue : {i // i ∈ (E.observed.member ()).sensed})
    (ans : Fin N) (P : Fixed.Preparation E cue.val) (history delay : List (Fixed.Stretch N))
    (hh : Fixed.follows E 0 history) (hd : Fixed.follows E (Fixed.duration history) delay)
    (level ℓ : ℝ≥0) (ht : ∀ ω t, t < ℓ →
      E.observed.input (Fixed.duration history + Fixed.duration delay + t) ω () =
        (Fixed.cueInput cue.val level).val) :
    let hI := E.admitted ()
    let α := (E.observed.member ()).reads.awarenessBar
    let c := Fixed.duration history + Fixed.duration delay
    let Z := Fixed.stateAt P
    let Q := Fixed.killed hI cue.val ans α level ℓ
    let g := Fixed.success hI cue.val ans α level ℓ
    let A := probeHit E () ans c ℓ α
    (∀ ω, Z 0 ω = (E.observed.path () 0 ω, P.memory ω)) ∧
    (∀ (s L : ℝ≥0) (u : Fixed.Receipt N), Fixed.ScheduledAt E s L u →
      Measurable (Fixed.response hI cue.val u L) ∧
      ((fun ω ↦ Fixed.response hI cue.val u L (Z s ω,
        A1553NativeStopping.originalDrivers μ (A699Shared.cutBrownian B (fun _ ↦ s)) ω)) =ᵐ[μ]
        fun ω ↦ (Fixed.cutPath E s L ω, Z (s + L) ω)) ∧
      ∀ f : Fixed.State N n p q → ℝ, BoundedRead f →
        μ[(fun ω ↦ f (Z (s + L) ω)) | F s] =ᵐ[μ]
          fun ω ↦ act (Fixed.transition hI cue.val u L) f (Z s ω)) ∧
    (∀ (u : Fixed.Receipt N) (f : Fixed.State N n p q → ℝ), BoundedRead f →
      ∀ z, act (Fixed.transition hI cue.val u 0) f z = f z) ∧
    (∀ z, Q z Set.univ ≤ 1 ∧ g z = 1 - act Q (fun _ ↦ 1) z) ∧
    Aᶜ = {ω | ∀ t ≤ ℓ, GivenCompleteHistory.activity E.observed () (c + t) ω ans < α} ∧
    (∀ f : Fixed.State N n p q → ℝ, BoundedRead f →
      μ[Aᶜ.indicator (fun ω ↦ f (Z (c + ℓ) ω)) | F c] =ᵐ[μ] fun ω ↦ act Q f (Z c ω)) ∧
    (μ[A.indicator (1 : Ω → ℝ) | F c] =ᵐ[μ] fun ω ↦ g (Z c ω)) ∧
    (∀ z, α ≤ mindActivity z.1 ans → g z = 1) ∧
    (∀ z, Fixed.success hI cue.val ans α level 0 z = if α ≤ mindActivity z.1 ans then 1 else 0) ∧
    (∀ f : Fixed.State N n p q → ℝ, BoundedRead f →
      ∫ ω, f (Z c ω) ∂μ =
        ∫ z, Fixed.product hI cue.val history (Fixed.product hI cue.val delay f) z ∂(μ.map (Z 0))) ∧
    μ.real A =
      ∫ z, Fixed.product hI cue.val history (Fixed.product hI cue.val delay g) z
        ∂(μ.map (Z 0)) := by
  dsimp only
  let hI := E.admitted ()
  let α := (E.observed.member ()).reads.awarenessBar
  let c := Fixed.duration history + Fixed.duration delay
  have htest : Fixed.Prescribed E c ℓ (Fixed.cueInput cue.val level) := by
    refine ⟨fun j hj ↦ ?_, .of_forall ht⟩
    have hne : j ≠ cue.val := fun he ↦ hj (he ▸ cue.property)
    simp [Fixed.cueInput, hne]
  exact ⟨Fixed.starting_state P, fun s L u hu ↦
    ⟨Fixed.measurable_response hI cue.val u L,
      Fixed.response_original hI P rfl floor hnull s (hu.prescribed E),
      fun _ hf ↦ Fixed.boundary_read hI P rfl floor hnull s (hu.prescribed E) hf⟩,
    fun u f hf ↦ Fixed.transition_zero hI cue.val u f hf.1,
    fun z ↦ ⟨Fixed.killed_mass hI cue.val ans α level ℓ z,
      Fixed.success_one hI cue.val ans α level ℓ z⟩,
    closed_survival E () ans c ℓ α,
    fun _ hf ↦ Fixed.killed_read hI ans α P rfl floor hnull c htest hf,
    Fixed.success_conditional hI ans α P rfl floor hnull c htest,
    Fixed.aware hI cue.val ans α level ℓ, Fixed.success_zero hI cue.val ans α level,
    fun _ hf ↦ Fixed.history_delay_mean hI P rfl floor hnull history delay hh hd hf,
    Fixed.recall_product hI P rfl floor hnull history delay hh hd ans α level ℓ htest⟩

end
end MindFormal.A1626RecallRestart
