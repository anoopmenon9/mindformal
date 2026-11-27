import MindFormal.Example.A617Judgment.EpisodeWorld
import MindFormal.Tools.A617Judgment.DelayedObservation
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.CalendarProgram
noncomputable section
open Set MeasureTheory ProbabilityTheory A617Judgment
  A617Judgment.Episodes A617Judgment.EpisodeFamily
open LevyStochCalc.Probability
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (P : Parameters) (G : EquationGround Ω (Coord N))
    (q : ℝ≥0) (ρ : Measure (Fin N → Fin N)) [IsProbabilityMeasure ρ]
    (C : ClockRealization G q ρ) {K : ℕ} {T : ℝ}

def input (U Lq : ℝ) (K : ℕ) (T : ℝ) (initial : Fin N) (u : ℝ → Fin N → ℝ)
    (ω : Ω) (t : ℝ) : Fin N → ℝ :=
  if t ≤ T then trainInput G q ρ C U K T initial ω t
  else if t ≤ T+Lq then 0 else u t

omit [NeZero N] in
theorem input_progressive (U Lq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin N) (u : ℝ → Fin N → ℝ)
    (hum : ∀ i, Measurable (fun t ↦ u t i))
    (i : Fin N) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ input G q ρ C U Lq K T initial u ω t i) := by
  have hp : ProgressivelyMeasurable (OwnNoiseToolkit.realFiltration G.filtration)
      (fun (_ : Ω) t ↦ u t i) := by
    apply ProgressivelyMeasurable.of_isStronglyProgressive
    intro s
    exact ((hum i).comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
  have hz : ProgressivelyMeasurable (OwnNoiseToolkit.realFiltration G.filtration)
      (fun (_ : Ω) (_ : ℝ) ↦ (0:ℝ)) := by
    apply ProgressivelyMeasurable.of_isStronglyProgressive
    intro s
    exact measurable_const.stronglyMeasurable
  have hfuture := progressive_time_ite hz hp (Iic (T+Lq)) measurableSet_Iic
  simpa only [input,mem_Iic,ite_apply,Pi.zero_apply] using
    progressive_time_ite (trainInput_progressive G q ρ C U hT hTK initial i)
      hfuture (Iic T) measurableSet_Iic

def world {U : ℝ} (hU : 0 ≤ U) (Lq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin N) (u : ℝ → Fin N → ℝ)
    (hum : ∀ i, Measurable (fun t ↦ u t i))
    {Umax : ℝ} (hUmax : 0 ≤ Umax)
    (hu0 : ∀ t i, 0 ≤ u t i) (hu : ∀ t i, u t i ≤ Umax) : ConstructedWorld (mind P) G :=
  progressiveWorld (mind P) G (input G q ρ C U Lq K T initial u)
    (input_progressive G q ρ C U Lq hT hTK initial u hum)
    (by
      intro ω t _ i
      dsimp only [input]
      split_ifs
      · dsimp only [trainInput,portSignal]
        split_ifs <;> positivity
      · exact le_rfl
      · exact hu0 t i)
    (by intro _ _ _ i hi; exact False.elim (hi (Finset.mem_univ i)))
    (max U Umax) (hUmax.trans (le_max_right _ _))
    (by
      intro ω t _
      apply (pi_norm_le_iff_of_nonneg (hUmax.trans (le_max_right U _))).2
      intro i
      dsimp only [input]
      split_ifs
      · dsimp only [trainInput,portSignal]
        split_ifs <;> simp only [Real.norm_eq_abs,abs_of_nonneg hU,abs_zero]
        · exact le_max_left _ _
        · exact hUmax.trans (le_max_right _ _)
      · simpa using hUmax.trans (le_max_right U Umax)
      · rw [Real.norm_eq_abs,abs_of_nonneg (hu0 t i)]
        exact (hu t i).trans (le_max_right _ _))

omit [NeZero N] in
theorem input_native (hG : CompletedEquationGround G) (H : ℝ≥0)
    {U : ℝ} (hU : 0 ≤ U) (Lq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin N) (u : ℝ → Fin N → ℝ)
    (hum : ∀ i, Measurable (fun t ↦ u t i))
    {Umax : ℝ} (hUmax : 0 ≤ Umax)
    (hu0 : ∀ t i, 0 ≤ u t i) (hu : ∀ t i, u t i ≤ Umax) (ω : Ω)
    (hω : (experimentWorld P G hG H
      (world P G q ρ C hU Lq hT hTK initial u hum hUmax hu0 hu)).own.data.toPhysicalNoiseData.Good
          ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((experimentWorld P G hG H
      (world P G q ρ C hU Lq hT hTK initial u hum hUmax hu0 hu)).supportHistory ω).input t =
      input G q ρ C U Lq K T initial u ω t := by
  let E := experimentWorld P G hG H
    (world P G q ρ C hU Lq hT hTK initial u hum hUmax hu0 hu)
  let R := E.supportHistory ω
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht,by simp [Real.coe_toNNReal _ ht]⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0) = _
  rw [ite_eq_left hω]
  rfl

end
end MindFormal.A695LogicPaper.CalendarProgram
