import MindFormal.Run.A784CutWellPosed.Step
set_option linter.style.header false
set_option maxSynthPendingDepth 8
set_option backward.isDefEq.respectTransparency false

/-! Uniqueness stopped at a time, across two worlds that agree up to it.

A complete experiment whose world is a program, entering like another experiment at time zero,
is (given the restart coupling of its own world from time zero) the constructed run of the other's
complete entering information under its program (`identify_from`). Hence two such experiments
of the same mind, entering alike, whose programs read the same before `S`, have the same paths
through `S` (`experiments_cross`), and the same complete information at every time through `S`. -/

namespace MindFormal.A784CutWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld GroupsWorld.PrimitiveGroup
  A775KilledProbe A759CompleteRestart A769RestartConsumers A764RetentionMonotone A699Shared
open scoped NNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  [ℱ.IsRightContinuous] (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

include hnull in
/-- **Identification from another's entering information.** -/
theorem identify_from
    {E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (floor' : A674GeneralNoise.FloorOnly E') (hm : E'.observed.member = E.observed.member)
    (hr : E'.observed.release = E.observed.release)
    (hp : E'.observed.pulseRemaining = E.observed.pulseRemaining)
    (h0 : ∀ᵐ ω ∂μ, ∀ a, E'.observed.path a 0 ω = E.observed.path a 0 ω)
    {u : Program A N} (hu : Exogenous E' u)
    (ha : Admissible (fun a ↦ (E.observed.member a).sensed) u)
    {Rec : Type*} [MeasurableSpace Rec] {I : Instrument A N n V Λ Unit Unit Rec}
    (P : WellPosed hB E'.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u 0) I) :
    ∀ᵐ ω ∂μ, ∀ a t, E'.observed.path a t ω = (programRun hnull E ha).observed.path a t ω := by
  have hent : ∀ᵐ ω ∂μ, infoAt E'.observed 0 ω = infoAt (programRun hnull E ha).observed 0 ω := by
    filter_upwards [runOf_initial hnull _ _ (programBound_spec ha), h0] with ω hi h0'
    refine infoAt_congr (X := E'.observed) (Y := (programRun hnull E ha).observed) hm hr hp
      fun a t ht ↦ ?_
    rw [nonpos_iff_eq_zero.mp ht, h0' a]
    exact (hi a).symm
  filter_upwards [contRecord_eq_of_coupling floor' (runOf_floorOnly hnull _ _ _) hu
    (programRun_exogenous hnull E _) hm.symm 0 P hent] with ω h a t
  have := contRecord_path h a t
  simp only [cutAt, cutObserved, zero_add] at this
  exact this

include hnull in
/-- **Uniqueness stopped at a time across two worlds.** Two complete experiments of the same mind
whose worlds are programs, entering alike at time zero (state, both remaining releases, live
pulses), each with the restart coupling of its own world from time zero, have the same paths
through every `S` before which their programs read the same. -/
theorem experiments_cross
    {E E' : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
    (floor : A674GeneralNoise.FloorOnly E) (floor' : A674GeneralNoise.FloorOnly E')
    (hm : E'.observed.member = E.observed.member)
    (hr : E'.observed.release = E.observed.release)
    (hp : E'.observed.pulseRemaining = E.observed.pulseRemaining)
    (h0 : ∀ᵐ ω ∂μ, ∀ a, E'.observed.path a 0 ω = E.observed.path a 0 ω)
    {u u' : Program A N} (hu : Exogenous E u) (hu' : Exogenous E' u')
    {Rec Rec' : Type*} [MeasurableSpace Rec] [MeasurableSpace Rec']
    {I : Instrument A N n V Λ Unit Unit Rec} {I' : Instrument A N n V Λ Unit Unit Rec'}
    (P : WellPosed hB E.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u 0) I)
    (P' : WellPosed hB E'.observed.member (afterRespond (n := n) (V := V) (Λ := Λ) u' 0) I')
    {S : ℝ≥0} (hag : ∀ t < S, u t = u' t) :
    ∀ᵐ ω ∂μ, ∀ a t, t ≤ S → E.observed.path a t ω = E'.observed.path a t ω := by
  have ha' : Admissible (fun a ↦ (E.observed.member a).sensed) u' :=
    hm ▸ admissible_of_exogenous E' hu'
  filter_upwards [identify hnull floor hu P, identify_from hnull floor' hm hr hp h0 hu' ha' P',
    programRun_cross hnull E (admissible_of_exogenous E hu) ha' hag] with ω h1 h2 h3 a t ht
  rw [h1 a t, h2 a t]
  exact h3 a t ht

end
end MindFormal.A784CutWellPosed
