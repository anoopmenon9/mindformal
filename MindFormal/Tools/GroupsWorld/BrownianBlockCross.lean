import MindFormal.Tools.GroupsWorld.StoppedBrownianCross
set_option linter.style.header false

/-! Interval cross-variation for arbitrary original source indices and
measurable random block coefficients, on the given common ground. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open StochasticCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

theorem stopped_brownian_covariation_of_le (hB : IsBrownianReal B μ)
    {b c : ℝ≥0} (hbc : b ≤ c) (t : ℝ≥0) :
    TendstoInMeasure μ (fun n ↦ quadraticCovariationApprox
      (fun s ω ↦ B (min s b) ω) (fun s ω ↦ B (min s c) ω) t (n + 1))
        atTop (fun _ ↦ ((min t b : ℝ≥0) : ℝ)) := by
  let X : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (min s b) ω
  let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (min s c) ω
  have hXm : ∀ s, AEStronglyMeasurable (X s) μ := fun s ↦
    (hB.toIsPreBrownianReal.aemeasurable (min s b)).aestronglyMeasurable
  have hYm : ∀ s, AEStronglyMeasurable (Y s) μ := fun s ↦
    (hB.toIsPreBrownianReal.aemeasurable (min s c)).aestronglyMeasurable
  have hX : HasQuadraticVariationInProbabilityAt X μ t
      (fun _ ↦ ((min t b : ℝ≥0) : ℝ)) :=
    quadraticVariation_stopped_brownian_inProbability hB b t
  have hY : HasQuadraticVariationInProbabilityAt Y μ t
      (fun _ ↦ ((min t c : ℝ≥0) : ℝ)) :=
    quadraticVariation_stopped_brownian_inProbability hB c t
  have hblocks := quadraticVariation_two_disjoint_brownian_blocks
    hB (a := 0) (b := b) (c := b) (d := c) bot_le le_rfl hbc 2 1 t
  have hsum : HasQuadraticVariationInProbabilityAt
      (fun s ω ↦ X s ω + Y s ω) μ t
      (fun _ ↦ 4 * ((min t b : ℝ≥0) : ℝ) +
        (((min t c - min t b : ℝ≥0) : ℝ))) := by
    have hadd := hblocks.add_timeConstant (fun ω ↦ 2 * B 0 ω)
    apply hadd.congr
    · intro s
      filter_upwards with ω
      dsimp only [X, Y]
      rw [min_eq_right (show (0 : ℝ≥0) ≤ s from bot_le)]
      norm_num only [OfNat.ofNat, one_mul]
      ring
    · filter_upwards with ω
      rw [min_eq_right (show (0 : ℝ≥0) ≤ t from bot_le), tsub_zero,
        NNReal.coe_sub (min_le_min le_rfl hbc)]
      norm_num only [OfNat.ofNat, one_pow, one_mul, NNReal.coe_zero]
  have hcov := tendstoInMeasure_quadraticCovariationApprox hXm hYm hX hY hsum
  apply hcov.congr_right
  filter_upwards with ω
  rw [NNReal.coe_sub (min_le_min le_rfl hbc)]
  ring

theorem stopped_brownian_covariation (hB : IsBrownianReal B μ) (b c t : ℝ≥0) :
    TendstoInMeasure μ (fun n ↦ quadraticCovariationApprox
      (fun s ω ↦ B (min s b) ω) (fun s ω ↦ B (min s c) ω) t (n + 1))
        atTop (fun _ ↦ ((min t (min b c) : ℝ≥0) : ℝ)) := by
  rcases le_total b c with hbc | hcb
  · simpa only [min_eq_left hbc] using stopped_brownian_covariation_of_le hB hbc t
  · have hrev := stopped_brownian_covariation_of_le hB hcb t
    apply hrev.congr
    · intro n
      filter_upwards with ω
      exact quadraticCovariationApprox_comm _ _ t (n + 1) ω
    · filter_upwards with ω
      simp only [min_eq_right hcb]

def clippedIntervalCross (a b c d t : ℝ≥0) : ℝ :=
  (min t (min b d) : ℝ≥0) - (min t (min b c) : ℝ≥0) -
    (min t (min a d) : ℝ≥0) + (min t (min a c) : ℝ≥0)

theorem clippedIntervalCross_comm (a b c d t : ℝ≥0) :
    clippedIntervalCross a b c d t = clippedIntervalCross c d a b t := by
  unfold clippedIntervalCross
  simp only [min_comm]
  ring

variable {J : Type*} [DecidableEq J] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {W : J → ℝ≥0 → Ω → ℝ}

theorem stopped_source_covariation (hW : BrownianFiltration μ ℱ W)
    (j k : J) (b c t : ℝ≥0) :
    TendstoInMeasure μ (fun n ↦ quadraticCovariationApprox
      (fun s ω ↦ W j (min s b) ω) (fun s ω ↦ W k (min s c) ω) t (n + 1))
        atTop (fun _ ↦ if j = k then ((min t (min b c) : ℝ≥0) : ℝ) else 0) := by
  by_cases hjk : j = k
  · subst k
    simpa only [ite_true] using stopped_brownian_covariation (hW.brownian j) b c t
  · simp only [ite_eq_right hjk]
    exact independent_stopped_brownian_covariation (hW.brownian j).toIsPreBrownianReal
      (hW.brownian k).toIsPreBrownianReal (hW.measurable j) (hW.measurable k)
      (hW.joint_independent.indepFun hjk) b c t

theorem source_interval_covariation (hW : BrownianFiltration μ ℱ W)
    (j k : J) (a b c d t : ℝ≥0) :
    TendstoInMeasure μ (fun n ↦ quadraticCovariationApprox
      (fun s ω ↦ W j (min s b) ω - W j (min s a) ω)
      (fun s ω ↦ W k (min s d) ω - W k (min s c) ω) t (n + 1))
        atTop (fun _ ↦ if j = k then clippedIntervalCross a b c d t else 0) := by
  have hm (i : J) (u s : ℝ≥0) : AEStronglyMeasurable (fun ω ↦ W i (min s u) ω) μ :=
    (hW.measurable i _).aestronglyMeasurable
  have hBD := stopped_source_covariation hW j k b d t
  have hBC := stopped_source_covariation hW j k b c t
  have hAD := stopped_source_covariation hW j k a d t
  have hAC := stopped_source_covariation hW j k a c t
  have hBinterval := tendstoInMeasure_quadraticCovariationApprox_linearCombination_right
    hBD hBC (hm j b) (hm k d) (hm k c) 1 (-1)
  have hAinterval := tendstoInMeasure_quadraticCovariationApprox_linearCombination_right
    hAD hAC (hm j a) (hm k d) (hm k c) 1 (-1)
  have hDCm : ∀ s, AEStronglyMeasurable
      (fun ω ↦ 1 * W k (min s d) ω + (-1) * W k (min s c) ω) μ := fun s ↦
    (aestronglyMeasurable_const.mul (hm k d s)).add
      (aestronglyMeasurable_const.mul (hm k c s))
  have hinterval := tendstoInMeasure_quadraticCovariationApprox_linearCombination_left
    hBinterval hAinterval (hm j b) (hm j a) hDCm 1 (-1)
  apply hinterval.congr
  · intro n
    filter_upwards with ω
    unfold quadraticCovariationApprox
    apply Finset.sum_congr rfl
    intro i _
    ring
  · filter_upwards with ω
    by_cases hjk : j = k
    · simp only [ite_eq_left hjk, clippedIntervalCross]
      ring
    · simp only [ite_eq_right hjk, mul_zero, add_zero]

theorem random_source_interval_covariation (hW : BrownianFiltration μ ℱ W)
    (j k : J) (a b c d t : ℝ≥0) (r q : Ω → ℝ)
    (hr : AEStronglyMeasurable r μ) (hq : AEStronglyMeasurable q μ) :
    TendstoInMeasure μ (fun n ↦ quadraticCovariationApprox
      (fun s ω ↦ r ω * (W j (min s b) ω - W j (min s a) ω))
      (fun s ω ↦ q ω * (W k (min s d) ω - W k (min s c) ω)) t (n + 1))
        atTop (fun ω ↦ r ω * q ω *
          (if j = k then clippedIntervalCross a b c d t else 0)) := by
  exact tendstoInMeasure_quadraticCovariationApprox_timeConstant_mul
    (source_interval_covariation hW j k a b c d t)
    (fun s ↦ ((hW.measurable j _).sub (hW.measurable j _)).aestronglyMeasurable)
    (fun s ↦ ((hW.measurable k _).sub (hW.measurable k _)).aestronglyMeasurable)
    r q hr hq

end
end MindFormal.GroupsWorld
