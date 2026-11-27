import MindFormal.Example.A617Judgment.SupportExperiment
import MindFormal.Example.A617Judgment.EpisodeWorld
set_option linter.style.header false

/-! The S12 common curriculum on the original ground, followed by its
blank and an item-independent display. All states start at zero. -/
namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory ProbabilityTheory Episodes
open LevyStochCalc.Probability
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

omit [NeZero d]

structure ClockRealization {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Coord d)) (q : ℝ≥0)
    (ρ : Measure (Fin d → Fin d)) [IsProbabilityMeasure ρ] where
  sample : Ω → Clock.Space (Fin d → Fin d)
  marginal : MeasurePreserving sample G.μ (Clock.law q ρ)
  past : ∀ t, Measurable[OwnNoiseToolkit.realFiltration G.filtration t,
    Clock.filtration q ρ t] sample

structure Curriculum (P : Parameters d) where
  U : ℝ
  reward : Fin 2 → Fin d → ℝ
  Y0 : ℝ
  Y0_pos : 0 < Y0
  reward_nonneg : ∀ b i, 0 ≤ reward b i
  reward_le : ∀ b i, reward b i ≤ Y0
  query_below_training : 2*P.R < U
  primary_quiet : P.dp*Y0 < P.R/2

namespace Curriculum
variable {P : Parameters d} (D : Curriculum P)

theorem U_pos : 0 < D.U := lt_trans (by linarith [P.R_pos]) D.query_below_training

def level (s : Fin d) : Port d → ℝ :=
  Pi.single (optionPort s) D.U+
    Pi.single (primaryPort d 0) (P.dp*D.reward 0 s)+
    Pi.single (primaryPort d 1) (P.dp*D.reward 1 s)

theorem level_nonneg (s : Fin d) : 0 ≤ D.level s := by
  have hU := D.U_pos
  have hdp := P.dp_pos
  have h0 := D.reward_nonneg 0 s
  have h1 := D.reward_nonneg 1 s
  intro i
  simp only [level,Pi.add_apply,Pi.zero_apply,Pi.single_apply]
  split_ifs <;> positivity

end Curriculum

namespace Parameters
variable (P : Parameters d)

def queryInput (M : Finset (Fin d)) (background : ℝ) : Port d → ℝ :=
  (∑ i ∈ M, Pi.single (optionPort i) P.R)+
    Pi.single (backgroundPort d) (P.R*background/P.ε)

theorem queryInput_nonneg (M : Finset (Fin d)) {background : ℝ} (hb : 0 ≤ background) :
    0 ≤ P.queryInput M background := by
  have hR := P.R_pos
  have hε := P.ε_pos
  apply add_nonneg
  · exact Finset.sum_nonneg fun i _ ↦ by
      intro j
      simp only [Pi.zero_apply,Pi.single_apply]
      split_ifs <;> positivity
  · intro j
    simp only [Pi.zero_apply,Pi.single_apply]
    split_ifs <;> positivity

variable {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Coord d)) (q : ℝ≥0)
    (ρ : Measure (Fin d → Fin d)) [IsProbabilityMeasure ρ]
    (C : ClockRealization G q ρ) (D : Curriculum P)

def trainInput (K : ℕ) (T : ℝ) (initial : Fin d) (ω : Ω) (t : ℝ) : Port d → ℝ :=
  D.level (Clock.stoppedWorld K T initial t (C.sample ω))

theorem trainInput_progressive (K : ℕ) {T : ℝ} (hT : 0 < T) (hTK : T < K)
    (initial : Fin d) (i : Port d) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ P.trainInput G q ρ C D K T initial ω t i) := by
  let f : Fin d → ℝ := fun s ↦ D.level s i
  have hm : Measurable f := measurable_of_countable _
  have hc : Continuous f := continuous_of_discreteTopology
  apply progressivelyMeasurable_of_rightContinuous
  · intro t
    exact hm.comp ((Clock.stoppedWorld_adapted q ρ hT hTK initial t).comp (C.past t))
  · intro ω t
    exact ((Clock.stoppedWorld_cadlag K T initial (C.sample ω)).isRightContinuous.continuous_comp
      hc) t

def programInput (K : ℕ) (T Lb : ℝ) (initial : Fin d) (M : Finset (Fin d))
    (background : ℝ) (ω : Ω) (t : ℝ) : Port d → ℝ :=
  if t ≤ T then P.trainInput G q ρ C D K T initial ω t
  else if t ≤ T+Lb then 0 else P.queryInput M background

theorem programInput_progressive (K : ℕ) {T : ℝ} (hT : 0 < T) (hTK : T < K)
    (Lb : ℝ) (initial : Fin d) (M : Finset (Fin d)) (background : ℝ) (i : Port d) :
    ProgressivelyMeasurable (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ P.programInput G q ρ C D K T Lb initial M background ω t i) := by
  have hp (a : ℝ) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration) (fun (_ : Ω) (_ : ℝ) ↦ a) :=
    progressivelyMeasurable_of_rightContinuous (fun _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const.continuousAt.continuousWithinAt)
  simpa only [programInput,mem_Iic,ite_apply,Pi.zero_apply] using
    EpisodeFamily.progressive_time_ite
      (P.trainInput_progressive G q ρ C D K hT hTK initial i)
      (EpisodeFamily.progressive_time_ite (hp 0) (hp (P.queryInput M background i))
        (Iic (T+Lb)) measurableSet_Iic) (Iic T) measurableSet_Iic

def programWorld (K : ℕ) {T : ℝ} (hT : 0 < T) (hTK : T < K) (Lb : ℝ)
    (initial : Fin d) (M : Finset (Fin d)) {background : ℝ} (hb : 0 ≤ background) :
    ConstructedWorld P.mind G :=
  progressiveWorld P.mind G (P.programInput G q ρ C D K T Lb initial M background)
    (P.programInput_progressive G q ρ C D K hT hTK Lb initial M background)
    (by
      intro ω t _
      dsimp only [programInput]
      split_ifs
      · exact D.level_nonneg _
      · exact le_rfl
      · exact P.queryInput_nonneg M hb)
    (by intro _ _ _ i hi; exact False.elim (hi (Finset.mem_univ i)))
    (‖D.level‖+‖P.queryInput M background‖)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (by
      intro ω t _
      dsimp only [programInput]
      split_ifs
      · exact (norm_le_pi_norm D.level _).trans (le_add_of_nonneg_right (norm_nonneg _))
      · simpa only [norm_zero] using add_nonneg (norm_nonneg D.level)
          (norm_nonneg (P.queryInput M background))
      · exact le_add_of_nonneg_left (norm_nonneg _))

theorem program_input_native (hG : CompletedEquationGround G) (H : ℝ≥0)
    (K : ℕ) {T : ℝ} (hT : 0 < T) (hTK : T < K) (Lb : ℝ)
    (initial : Fin d) (M : Finset (Fin d)) {background : ℝ} (hb : 0 ≤ background)
    (ω : Ω) (hω : (P.experimentWorld G hG H
      (P.programWorld G q ρ C D K hT hTK Lb initial M hb)).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((P.experimentWorld G hG H
      (P.programWorld G q ρ C D K hT hTK Lb initial M hb)).supportHistory ω).input t=
      P.programInput G q ρ C D K T Lb initial M background ω t := by
  let E := P.experimentWorld G hG H (P.programWorld G q ρ C D K hT hTK Lb initial M hb)
  let F := E.supportHistory ω
  rw [physicalGlobal_input_eq F t.toNNReal t ⟨ht,by simp [Real.coe_toNNReal _ ht]⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0)=_
  rw [ite_eq_left hω]
  rfl

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
