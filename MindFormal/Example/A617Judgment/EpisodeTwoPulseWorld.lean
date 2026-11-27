import MindFormal.Example.A617Judgment.EpisodeAcquisitionWorld
set_option linter.style.header false

/-! PN3's actual no-reset calendar: the original stochastic training,
one blank, then replacement of the first evidence by the second evidence.
The causal world ignores actions and keeps the original clock and drivers. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Episodes
open LevyStochCalc.Probability
open scoped NNReal Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (P : Parameters) (G : EquationGround Ω (Coord N))
    (q : ℝ≥0) (ρ : Measure (Fin N → Fin N)) [IsProbabilityMeasure ρ]
    (C : ClockRealization G q ρ) {K : ℕ} {T : ℝ}

def twoPulseInput (U Lq Hq : ℝ) (K : ℕ) (T : ℝ) (initial a b : Fin N)
    (ω : Ω) (t : ℝ) : Fin N → ℝ :=
  if t ≤ T then trainInput G q ρ C U K T initial ω t
  else if t ≤ T+Lq then 0
  else if t ≤ T+Lq+Hq then Pi.single a P.activity.σ else Pi.single b P.activity.σ

omit [NeZero N] in
theorem twoPulseInput_progressive (U Lq Hq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial a b i : Fin N) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration)
      (fun ω t ↦ twoPulseInput P G q ρ C U Lq Hq K T initial a b ω t i) := by
  have hp (v : ℝ) : ProgressivelyMeasurable
      (OwnNoiseToolkit.realFiltration G.filtration) (fun (_ : Ω) (_ : ℝ) ↦ v) :=
    progressivelyMeasurable_of_rightContinuous (fun _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const.continuousAt.continuousWithinAt)
  simpa only [twoPulseInput,mem_Iic,ite_apply,Pi.zero_apply] using
    progressive_time_ite (trainInput_progressive G q ρ C U hT hTK initial i)
      (progressive_time_ite (hp 0)
        (progressive_time_ite (hp ((Pi.single a P.activity.σ : Fin N → ℝ) i))
          (hp ((Pi.single b P.activity.σ : Fin N → ℝ) i))
          (Iic (T+Lq+Hq)) measurableSet_Iic)
        (Iic (T+Lq)) measurableSet_Iic) (Iic T) measurableSet_Iic

def twoPulseWorld {U : ℝ} (hU : 0 ≤ U) (Lq Hq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial a b : Fin N) : ConstructedWorld (mind P) G :=
  progressiveWorld (mind P) G (twoPulseInput P G q ρ C U Lq Hq K T initial a b)
    (twoPulseInput_progressive P G q ρ C U Lq Hq hT hTK initial a b)
    (by
      have hσ := P.activity.σ_pos
      intro ω t _ i
      dsimp only [twoPulseInput]
      split_ifs
      · dsimp only [trainInput,portSignal]
        split_ifs <;> positivity
      · exact le_rfl
      · simp only [Pi.single_apply]
        split_ifs <;> positivity
      · simp only [Pi.single_apply]
        split_ifs <;> positivity)
    (by intro _ _ _ i hi; exact False.elim (hi (Finset.mem_univ i)))
    (max U P.activity.σ) (P.activity.σ_pos.le.trans (le_max_right _ _))
    (by
      intro ω t _
      apply (pi_norm_le_iff_of_nonneg (P.activity.σ_pos.le.trans (le_max_right U _))).2
      intro i
      have hσ : P.activity.σ ≤ max U P.activity.σ := le_max_right _ _
      have h0 : (0 : ℝ) ≤ max U P.activity.σ := P.activity.σ_pos.le.trans hσ
      have hs (e : Fin N) : ‖(Pi.single e P.activity.σ : Fin N → ℝ) i‖ ≤
          max U P.activity.σ := by
        simp only [Pi.single_apply]
        split_ifs
        · simpa only [Real.norm_eq_abs,abs_of_pos P.activity.σ_pos] using hσ
        · simpa only [norm_zero] using h0
      dsimp only [twoPulseInput]
      split_ifs
      · dsimp only [trainInput,portSignal]
        split_ifs <;> simp only [Real.norm_eq_abs,abs_of_nonneg hU,abs_zero]
        · exact le_max_left _ _
        · exact h0
      · simpa only [Pi.zero_apply,norm_zero] using h0
      · exact hs a
      · exact hs b)

omit [NeZero N] in
theorem twoPulse_input_native (hG : CompletedEquationGround G) (H : ℝ≥0)
    {U : ℝ} (hU : 0 ≤ U) (Lq Hq : ℝ) (hT : 0 < T) (hTK : T < K)
    (initial a b : Fin N) (ω : Ω)
    (hω : (experimentWorld P G hG H
      (twoPulseWorld P G q ρ C hU Lq Hq hT hTK initial a b)).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ((experimentWorld P G hG H
      (twoPulseWorld P G q ρ C hU Lq Hq hT hTK initial a b)).supportHistory ω).input t =
      twoPulseInput P G q ρ C U Lq Hq K T initial a b ω t := by
  let E := experimentWorld P G hG H (twoPulseWorld P G q ρ C hU Lq Hq hT hTK initial a b)
  let R := E.supportHistory ω
  rw [physicalGlobal_input_eq R t.toNNReal t ⟨ht,by simp [Real.coe_toNNReal _ ht]⟩]
  unfold PhysicalWorld.input
  rw [max_eq_left ht]
  change (if E.own.data.toPhysicalNoiseData.Good ω then _ else 0) = _
  rw [ite_eq_left hω]
  rfl

end
end MindFormal.A617Judgment.EpisodeFamily
