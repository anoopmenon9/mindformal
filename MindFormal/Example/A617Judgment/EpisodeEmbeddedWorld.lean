import MindFormal.Example.A617Judgment.EpisodeWorld
import MindFormal.Run.A617Judgment.ProgressiveWorld
import MindFormal.Tools.A617Judgment.EpisodeProgressive
set_option linter.style.header false

/-! The native episode program trains, blanks, then queries on one continuing
run. Its stochastic input is an adapted realization of the primitive Poisson
clock, and it ignores its own actions. No learned state is supplied. -/
namespace MindFormal.A617Judgment.EpisodeFamily.Embedded
noncomputable section
open Set MeasureTheory ProbabilityTheory Episodes EpisodeFamily
open LevyStochCalc.Probability
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} [NeZero N] [NeZero M]

/-- Primitive realization of the episode randomness on the original ground.
The past measurability condition expresses the world's filtration admission;
the ground independently retains all of its Brownian independence conditions. -/
structure ClockRealization (G : EquationGround Ω (Coord N)) (q : ℝ≥0)
    (ρ : Measure (Fin M → Fin M)) [IsProbabilityMeasure ρ] where
  sample : Ω → Clock.Space (Fin M → Fin M)
  marginal : MeasurePreserving sample G.μ (Clock.law q ρ)
  past : ∀ t, Measurable[OwnNoiseToolkit.realFiltration G.filtration t,
    Clock.filtration q ρ t] sample

variable (P : Parameters) (G : EquationGround Ω (Coord N))
    (q : ℝ≥0) (ρ : Measure (Fin M → Fin M)) [IsProbabilityMeasure ρ]
    (C : ClockRealization G q ρ) (embed : Fin M ↪ Fin N) {K : ℕ} {T : ℝ}

def trainInput (U : ℝ) (K : ℕ) (T : ℝ) (initial : Fin M)
    (ω : Ω) (t : ℝ) (i : Fin N) : ℝ :=
  if embed (Clock.stoppedWorld K T initial t (C.sample ω))=i then U else 0

omit [NeZero N] in
omit [NeZero M] in
theorem trainInput_progressive (U : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin M) (i : Fin N) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ trainInput G q ρ C embed U K T initial ω t i) := by
  let f : Fin M → ℝ := fun j ↦ if embed j = i then U else 0
  have hm : Measurable f := measurable_of_countable _
  have hc : Continuous f := continuous_of_discreteTopology
  have he : (fun ω t ↦ trainInput G q ρ C embed U K T initial ω t i) =
      (fun ω t ↦ f (Clock.stoppedWorld K T initial t (C.sample ω))) := by
    funext ω t
    by_cases h : embed (Clock.stoppedWorld K T initial t (C.sample ω)) = i <;>
      simp only [trainInput,f,h,ite_true,ite_false]
  rw [he]
  apply progressivelyMeasurable_of_rightContinuous
  · intro t
    exact hm.comp ((Clock.stoppedWorld_adapted q ρ hT hTK initial t).comp (C.past t))
  · intro ω t
    exact ((Clock.stoppedWorld_cadlag K T initial (C.sample ω)).isRightContinuous.continuous_comp
      hc) t

omit [NeZero N] in
theorem progressive_time_ite {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    {f g : Ω → ℝ → ℝ} (hf : ProgressivelyMeasurable ℱ f)
    (hg : ProgressivelyMeasurable ℱ g) (S : Set ℝ) (hS : MeasurableSet S) :
    ProgressivelyMeasurable ℱ (fun ω t ↦ if t ∈ S then f ω t else g ω t) := by
  apply ProgressivelyMeasurable.of_isStronglyProgressive
  intro t
  exact ((hf.isStronglyProgressive.isProgressive t).ite
    (hS.preimage (measurable_subtype_coe.comp measurable_fst))
    (hg.isStronglyProgressive.isProgressive t)).stronglyMeasurable

def programInput (U Lq : ℝ) (K : ℕ) (T : ℝ) (initial : Fin M) (e : Fin N)
    (ω : Ω) (t : ℝ) : Fin N → ℝ :=
  if t ≤ T then trainInput G q ρ C embed U K T initial ω t
  else if t ≤ T+Lq then 0 else Pi.single e P.activity.σ

omit [NeZero N] in
omit [NeZero M] in
theorem programInput_progressive (U Lq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin M) (e i : Fin N) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ programInput P G q ρ C embed U Lq K T initial e ω t i) := by
  have hp (a : ℝ) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration) (fun (_ : Ω) (_ : ℝ) ↦ a) :=
    progressivelyMeasurable_of_rightContinuous (fun _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const.continuousAt.continuousWithinAt)
  simpa only [programInput,mem_Iic,ite_apply,Pi.zero_apply] using
    progressive_time_ite (trainInput_progressive G q ρ C embed U hT hTK initial i)
    (progressive_time_ite (hp 0) (hp ((Pi.single e P.activity.σ : Fin N → ℝ) i))
      (Iic (T+Lq)) measurableSet_Iic) (Iic T) measurableSet_Iic

def programWorld {U : ℝ} (hU : 0 ≤ U) (Lq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin M) (e : Fin N) : ConstructedWorld (mind P) G :=
  progressiveWorld (mind P) G (programInput P G q ρ C embed U Lq K T initial e)
    (programInput_progressive P G q ρ C embed U Lq hT hTK initial e)
    (by
      intro ω t _ i
      dsimp only [programInput]
      split_ifs
      · dsimp only [trainInput,portSignal]
        split_ifs <;> positivity
      · exact le_rfl
      · by_cases hi : i = e
        · subst i
          simpa only [Pi.single_eq_same,Pi.zero_apply] using P.activity.σ_pos.le
        · simp only [Pi.single_eq_of_ne hi,Pi.zero_apply,le_refl])
    (by intro _ _ _ i hi; exact False.elim (hi (Finset.mem_univ i)))
    (max U P.activity.σ) (P.activity.σ_pos.le.trans (le_max_right _ _))
    (by
      intro ω t _
      apply (pi_norm_le_iff_of_nonneg (P.activity.σ_pos.le.trans (le_max_right U _))).2
      intro i
      dsimp only [programInput]
      split_ifs
      · dsimp only [trainInput,portSignal]
        split_ifs <;> simp only [Real.norm_eq_abs,abs_of_nonneg hU,abs_zero]
        · exact le_max_left _ _
        · exact P.activity.σ_pos.le.trans (le_max_right _ _)
      · simpa using P.activity.σ_pos.le.trans (le_max_right U P.activity.σ)
      · by_cases hi : i = e
        · subst i
          simpa only [Pi.single_eq_same,Real.norm_eq_abs,abs_of_pos P.activity.σ_pos] using
            le_max_right U P.activity.σ
        · simpa only [Pi.single_eq_of_ne hi,Real.norm_eq_abs,abs_zero] using
            P.activity.σ_pos.le.trans (le_max_right U P.activity.σ))

omit [NeZero N] in
omit [NeZero M] in
/-- On the solver's common event, the actual run receives this primitive
program, including its old value at each deterministic cut. -/
theorem program_input_native (hG : CompletedEquationGround G) (H : ℝ≥0)
    {U : ℝ} (hU : 0 ≤ U) (Lq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin M) (e : Fin N) (ω : Ω)
    (hω : (experimentWorld P G hG H
      (programWorld P G q ρ C embed hU Lq hT hTK initial e)).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((experimentWorld P G hG H
      (programWorld P G q ρ C embed hU Lq hT hTK initial e)).supportHistory ω).input t =
      programInput P G q ρ C embed U Lq K T initial e ω t := by
  let E := experimentWorld P G hG H (programWorld P G q ρ C embed hU Lq hT hTK initial e)
  let R := E.supportHistory ω
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht,by simp [Real.coe_toNNReal _ ht]⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0) = _
  rw [ite_eq_left hω]
  rfl

end
end MindFormal.A617Judgment.EpisodeFamily.Embedded
