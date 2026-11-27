import MindFormal.Example.A617Judgment.EpisodeEmbeddedWorld
set_option linter.style.header false

namespace MindFormal.A617Judgment.EpisodeFamily.Embedded.VectorProgram
noncomputable section
open Set MeasureTheory ProbabilityTheory Episodes
open LevyStochCalc.Probability
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} [NeZero N] [NeZero M]
    (P : Parameters) (G : EquationGround Ω (Coord N))
    (q : ℝ≥0) (ρ : Measure (Fin M → Fin M)) [IsProbabilityMeasure ρ]
    (C : ClockRealization G q ρ) (embed : Fin M ↪ Fin N) {K : ℕ} {T : ℝ}

def input (U Lq : ℝ) (K : ℕ) (T : ℝ) (initial : Fin M) (u : Fin N → ℝ)
    (ω : Ω) (t : ℝ) : Fin N → ℝ :=
  if t ≤ T then trainInput G q ρ C embed U K T initial ω t
  else if t ≤ T+Lq then 0 else u

omit [NeZero N] in
omit [NeZero M] in
theorem input_progressive (U Lq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin M) (u : Fin N → ℝ) (i : Fin N) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ input G q ρ C embed U Lq K T initial u ω t i) := by
  have hp (a : ℝ) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration) (fun (_ : Ω) (_ : ℝ) ↦ a) :=
    progressivelyMeasurable_of_rightContinuous (fun _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const.continuousAt.continuousWithinAt)
  simpa only [input,mem_Iic,ite_apply,Pi.zero_apply] using
    progressive_time_ite (trainInput_progressive G q ρ C embed U hT hTK initial i)
      (progressive_time_ite (hp 0) (hp (u i)) (Iic (T+Lq)) measurableSet_Iic)
      (Iic T) measurableSet_Iic

def world {U : ℝ} (hU : 0 ≤ U) (Lq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin M) (u : Fin N → ℝ) {Umax : ℝ} (hUmax : 0 ≤ Umax)
    (hu0 : ∀ i, 0 ≤ u i) (hu : ∀ i, u i ≤ Umax) : ConstructedWorld (mind P) G :=
  progressiveWorld (mind P) G (input G q ρ C embed U Lq K T initial u)
    (input_progressive G q ρ C embed U Lq hT hTK initial u)
    (by
      intro ω t _ i
      dsimp only [input]
      split_ifs
      · dsimp only [trainInput]
        split_ifs <;> positivity
      · exact le_rfl
      · exact hu0 i)
    (by intro _ _ _ i hi; exact False.elim (hi (Finset.mem_univ i)))
    (max U Umax) (hUmax.trans (le_max_right _ _))
    (by
      intro ω t _
      apply (pi_norm_le_iff_of_nonneg (hUmax.trans (le_max_right U _))).2
      intro i
      dsimp only [input]
      split_ifs
      · dsimp only [trainInput]
        split_ifs <;> simp only [Real.norm_eq_abs,abs_of_nonneg hU,abs_zero]
        · exact le_max_left _ _
        · exact hUmax.trans (le_max_right _ _)
      · simpa using hUmax.trans (le_max_right U Umax)
      · rw [Real.norm_eq_abs,abs_of_nonneg (hu0 i)]
        exact (hu i).trans (le_max_right _ _))

omit [NeZero N] in
omit [NeZero M] in
theorem input_native (hG : CompletedEquationGround G) (H : ℝ≥0)
    {U : ℝ} (hU : 0 ≤ U) (Lq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial : Fin M) (u : Fin N → ℝ) {Umax : ℝ} (hUmax : 0 ≤ Umax)
    (hu0 : ∀ i, 0 ≤ u i) (hu : ∀ i, u i ≤ Umax) (ω : Ω)
    (hω : (experimentWorld P G hG H
      (world P G q ρ C embed hU Lq hT hTK initial u hUmax hu0
          hu)).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((experimentWorld P G hG H
      (world P G q ρ C embed hU Lq hT hTK initial u hUmax hu0 hu)).supportHistory ω).input t =
      input G q ρ C embed U Lq K T initial u ω t := by
  let E := experimentWorld P G hG H
    (world P G q ρ C embed hU Lq hT hTK initial u hUmax hu0 hu)
  let R := E.supportHistory ω
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht,by simp [Real.coe_toNNReal _ ht]⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0) = _
  rw [ite_eq_left hω]
  rfl

end
end MindFormal.A617Judgment.EpisodeFamily.Embedded.VectorProgram
