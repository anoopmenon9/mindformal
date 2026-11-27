import MindFormal.Example.A617Choice.TrainingMind
import MindFormal.Example.A617Judgment.EpisodeWorld
import MindFormal.Run.A617Choice.ReturnWorld

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Judgment.Episodes
open LevyStochCalc.Probability
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Primitive reset randomness with its actual marginal and past filtration.
It supplies received episodes, without a state, writer or native-event premise. -/
structure ClockSource (G : EquationGround Ω (PageFamily.Coord (d + 3))) (q : ℝ≥0)
    (ρ : Measure (Fin d → Fin d)) [IsProbabilityMeasure ρ] where
  sample : Ω → Clock.Space (Fin d → Fin d)
  marginal : MeasurePreserving sample G.μ (Clock.law q ρ)
  past : ∀ t, Measurable[OwnNoiseToolkit.realFiltration G.filtration t,
    Clock.filtration q ρ t] sample

variable (G : EquationGround Ω (PageFamily.Coord (d + 3)))
    (q : ℝ≥0) (ρ : Measure (Fin d → Fin d)) [IsProbabilityMeasure ρ]
    (C : ClockSource G q ρ)

def cue (K : ℕ) (T : ℝ) (initial : Fin d) (ω : Ω) (t : ℝ) : Fin d :=
  Clock.stoppedWorld K T initial t (C.sample ω)

theorem cue_progressive (K : ℕ) (T : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin d) (f : Fin d → ℝ) :
    ProgressivelyMeasurable (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ f (cue G q ρ C K T initial ω t)) := by
  apply progressivelyMeasurable_of_rightContinuous
  · intro t
    exact (measurable_of_countable f).comp
      ((Clock.stoppedWorld_adapted q ρ hT hTK initial t).comp (C.past t))
  · intro ω t
    exact ((Clock.stoppedWorld_cadlag K T initial (C.sample ω)).isRightContinuous.continuous_comp
      (continuous_of_discreteTopology : Continuous f)) t

def program (K : ℕ) (T Lb : ℝ) (initial : Fin d)
    (train : Fin d → Fin (d + 3) → ℝ) (blank query : Fin (d + 3) → ℝ)
    (ω : Ω) (t : ℝ) : Fin (d + 3) → ℝ :=
  if t ≤ T then train (cue G q ρ C K T initial ω t)
  else if t ≤ T + Lb then blank else query

theorem program_progressive (K : ℕ) (T Lb : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin d) (train : Fin d → Fin (d + 3) → ℝ)
    (blank query : Fin (d + 3) → ℝ) (i : Fin (d + 3)) :
    ProgressivelyMeasurable (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ program G q ρ C K T Lb initial train blank query ω t i) := by
  have hp (a : ℝ) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration) (fun (_ : Ω) (_ : ℝ) ↦ a) :=
    progressivelyMeasurable_of_rightContinuous (fun _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const.continuousAt.continuousWithinAt)
  simpa only [program, mem_Iic, ite_apply] using
    A617Judgment.EpisodeFamily.progressive_time_ite
      (cue_progressive G q ρ C K T hT hTK initial (fun a ↦ train a i))
      (A617Judgment.EpisodeFamily.progressive_time_ite (hp (blank i)) (hp (query i))
        (Iic (T + Lb)) measurableSet_Iic) (Iic T) measurableSet_Iic

def baseWorld (P : Parameters d) (K : ℕ) (T Lb : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin d) (train : Fin d → Fin (d + 3) → ℝ)
    (blank query : Fin (d + 3) → ℝ)
    (ht : ∀ a, 0 ≤ train a) (hb : 0 ≤ blank) (hq : 0 ≤ query)
    (Umax : ℝ) (hUmax : 0 ≤ Umax)
    (hbt : ∀ a, ‖train a‖ ≤ Umax) (hbb : ‖blank‖ ≤ Umax) (hbq : ‖query‖ ≤ Umax) :
    ConstructedWorld (mind P) G :=
  A617Judgment.progressiveWorld (mind P) G
    (program G q ρ C K T Lb initial train blank query)
    (program_progressive G q ρ C K T Lb hT hTK initial train blank query)
    (by
      intro ω t _
      dsimp [program]
      split_ifs
      · exact ht _
      · exact hb
      · exact hq)
    (by intro _ _ _ i hi; exact False.elim (hi (Finset.mem_univ i)))
    Umax hUmax
    (by
      intro ω t _
      dsimp [program]
      split_ifs
      · exact hbt _
      · exact hbb
      · exact hbq)

/-- The native input program keeps the Poisson training, blank, query and
strict-past returns on one continuing run. Both primary deliveries remain in
blank and query. They are chosen in the primitive arrays below. -/
def world (P : Parameters d) (K : ℕ) (T Lb : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin d) (train : Fin d → Fin (d + 3) → ℝ)
    (blank query : Fin (d + 3) → ℝ)
    (ht : ∀ a, 0 ≤ train a) (hb : 0 ≤ blank) (hq : 0 ≤ query)
    (Umax : ℝ) (hUmax : 0 ≤ Umax)
    (hbt : ∀ a, ‖train a‖ ≤ Umax) (hbb : ‖blank‖ ≤ Umax) (hbq : ‖query‖ ≤ Umax)
    {εA : ℝ} (hA : 0 < εA) : ConstructedWorld (mind P) G :=
  addWorld (mind P) G
    (baseWorld G q ρ C P K T Lb hT hTK initial train blank query ht hb hq Umax hUmax hbt hbb hbq)
    (returnWorld (mind P) G (primarySet d) (fun _ _ ↦ Finset.mem_univ _) hA.le (P.base.pause false))

def zeroState (d : ℕ) : PhysicalState (d + 3) 2 Unit Unit :=
  ⟨0, ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩

def experiment (P : Parameters d) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (mind P) G) :
    StateExperiment Ω (d + 3) 2 Unit Unit (PageFamily.Coord (d + 3)) where
  mind := mind P
  admission := admission P
  ground := G
  completed := hG
  world := W
  start := ⟨fun _ ↦ zeroState d, measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := H
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ P.base.s
  bound_pos := fun _ ↦ P.base.s_pos
  amp_bound := by
    rintro (c | (c | (c | c))) z _ _ _ <;>
      simp [mind, PageFamily.matrix, sq_nonneg]

omit q ρ C in
theorem own_start (P : Parameters d) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (mind P) G) (ω : Ω) :
    ((experiment G P hG H W).supportHistory ω).state 0 = 0 := by
  rw [physicalGlobal_state_zero]
  rfl

omit q ρ C in
theorem own_input (P : Parameters d) (hG : CompletedEquationGround G) (H : ℝ≥0)
    (W : ConstructedWorld (mind P) G) (ω : Ω)
    (hω : (experiment G P hG H W).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((experiment G P hG H W).supportHistory ω).input t =
      strictPastInput W.world t
        ((((experiment G P hG H W).supportHistory ω).toFinite t.toNNReal).coupledHistory
          false).val ω := by
  let E := experiment G P hG H W
  let R := E.supportHistory ω
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht, by simp [Real.coe_toNNReal _ ht]⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0) = _
  rw [ite_eq_left hω]
  rfl

end
end MindFormal.A617Choice.TrainingFamily
