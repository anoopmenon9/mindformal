import MindFormal.Tools.A617Settling.Excitation
import MindFormal.Tools.BrownianFiltration
import MindFormal.Tools.A617Settling.ConditionalDamping
set_option linter.style.header false

/-! A countably determined version of ST10's tube, with a common positive
probability and a precise future-increment measurable space. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal

private instance : Nonempty (Icc (0 : ℝ≥0) 4) := ⟨⟨0, by norm_num⟩⟩

def blockSample (n : ℕ) : ℝ≥0 := (denseSeq (Icc (0 : ℝ≥0) 4) n).val

def blockTubeSet (ε : ℝ) : Set (ℝ≥0 → ℝ) :=
  {w | ∀ n : ℕ, |ε * w (blockSample n) - 4 * (blockSample n : ℝ)| ≤ 1 / 4}

theorem blockTubeSet_measurable (ε : ℝ) : MeasurableSet (blockTubeSet ε) := by
  simp only [blockTubeSet, ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  have hev : Measurable (fun w : ℝ≥0 → ℝ ↦ w (blockSample n)) :=
    measurable_pi_apply (blockSample n)
  have hm : Measurable (fun w : ℝ≥0 → ℝ ↦
      |ε * w (blockSample n) - 4 * (blockSample n : ℝ)|) :=
    ((hev.const_mul ε).sub_const
      (4 * (blockSample n : ℝ))).abs
  exact measurableSet_le hm measurable_const

theorem blockTubeSet_continuous {ε : ℝ} {w : ℝ≥0 → ℝ} (hw : Continuous w)
    (h : w ∈ blockTubeSet ε) :
    ∀ t ≤ (4 : ℝ≥0), |ε * w t - 4 * (t : ℝ)| ≤ 1 / 4 := by
  intro t ht
  apply (denseRange_denseSeq (Icc (0 : ℝ≥0) 4)).induction_on ⟨t, bot_le, ht⟩
    (p := fun t ↦ |ε * w t - 4 * (t : ℝ≥0)| ≤ 1 / 4)
  · exact isClosed_le (by fun_prop) continuous_const
  · intro n
    exact h n

theorem blockTubeSet_positive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) {ε : ℝ} (hε : 0 < ε) :
    0 < μ {ω | (fun t ↦ B t ω) ∈ blockTubeSet ε} := by
  apply (four_unit_tube_probability hB hε).trans_le (measure_mono ?_)
  intro ω hω n
  exact (hω (blockSample n) (denseSeq (Icc (0 : ℝ≥0) 4) n).property.2).le

theorem blockTubeSet_common_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (hm : ∀ t, Measurable (B t))
    (ε : ℝ) (s : ℝ≥0) :
    μ {ω | (fun t ↦ B (s + t) ω - B s ω) ∈ blockTubeSet ε} =
      gaussianLimit (blockTubeSet ε) := by
  have hm' : Measurable (fun ω t ↦ B (s + t) ω - B s ω) :=
    Measurable.of_eval (fun t ↦ (hm (s + t)).sub (hm s))
  have hlaw := (hB.shift s).toIsPreBrownianReal.hasLaw_gaussianLimit hm'.aemeasurable
  exact hlaw.measure_eq (blockTubeSet_measurable ε)

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

@[instance_reducible] def freshSpace (B : J → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ fun p : J × ℝ≥0 ↦ B p.1 (s + p.2) ω - B p.1 s ω)
    inferInstance

def blockTubeEvent (ε : ℝ) (B : J → ℝ≥0 → Ω → ℝ) (j : J) (s : ℝ≥0) : Set Ω :=
  {ω | (fun t ↦ B j (s + t) ω - B j s ω) ∈ blockTubeSet ε}

omit mΩ in
theorem blockTubeEvent_future (ε : ℝ) (B : J → ℝ≥0 → Ω → ℝ) (j : J) (s : ℝ≥0) :
    MeasurableSet[freshSpace B s] (blockTubeEvent ε B j s) := by
  have hU : @Measurable Ω (J × ℝ≥0 → ℝ) (freshSpace B s) inferInstance
      (fun ω p ↦ B p.1 (s + p.2) ω - B p.1 s ω) := Measurable.of_comap_le le_rfl
  have he : Measurable (fun w : J × ℝ≥0 → ℝ ↦ fun t : ℝ≥0 ↦ w (j, t)) :=
    Measurable.of_eval (fun t ↦ measurable_pi_apply (j, t))
  exact (blockTubeSet_measurable ε).preimage (he.comp hU)

theorem freshSpace_le (hB : BrownianFiltration μ ℱ B) (s : ℝ≥0) : freshSpace B s ≤ mΩ := by
  apply Measurable.comap_le
  apply Measurable.of_eval
  intro p
  exact (hB.measurable p.1 (s + p.2)).sub (hB.measurable p.1 s)

def blockProbability (ε : ℝ) : ℝ := (gaussianLimit (blockTubeSet ε)).toReal

theorem blockProbability_mem [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) {ε : ℝ} (hε : 0 < ε) :
    blockProbability ε ∈ Ioc (0 : ℝ) 1 := by
  have he := blockTubeSet_common_mass (hB.brownian j) (hB.measurable j) ε 0
  have hp := blockTubeSet_positive ((hB.brownian j).shift 0) hε
  have he' : μ.real (blockTubeEvent ε B j 0) = blockProbability ε :=
    congrArg ENNReal.toReal he
  rw [← he']
  exact ⟨ENNReal.toReal_pos (ne_of_gt hp) (measure_ne_top _ _), measureReal_le_one⟩

/-- ST10 follows from the original independent fresh activity block. The
dose remains endogenous; only its measurable nonnegative value and its
pathwise lower bound on the tube enter this tool. -/
theorem fresh_block_contraction [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (s : ℝ≥0) (ε : ℝ)
    (D : Ω → ℝ) (hm : @Measurable Ω ℝ mΩ inferInstance D) {h : ℝ}
    (h0 : ∀ᵐ ω ∂μ, 0 ≤ D ω)
    (hd : ∀ᵐ ω ∂μ, ω ∈ blockTubeEvent ε B j s → h ≤ D ω) :
    μ[fun ω ↦ Real.exp (-2 * D ω) | ℱ s] ≤ᵐ[μ]
      fun _ ↦ contraction (blockProbability ε) h := by
  have hc := conditional_exponential_bound (ℱ s) (freshSpace B s) (ℱ.le s)
    (freshSpace_le hB s) (hB.future_independent s).symm
    (blockTubeEvent ε B j s) (blockTubeEvent_future ε B j s) D hm h0 hd
  have he : μ.real (blockTubeEvent ε B j s) = blockProbability ε :=
    congrArg ENNReal.toReal
      (blockTubeSet_common_mass (hB.brownian j) (hB.measurable j) ε s)
  simpa only [he] using hc

end
end MindFormal.A617Settling
