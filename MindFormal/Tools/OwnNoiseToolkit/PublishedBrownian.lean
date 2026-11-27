import MindFormal.Tools.ScalarExit.ContinuousGround
import LevyStochCalc.Brownian.Filtered
import LevyStochCalc.Brownian.Multidim
set_option linter.style.header false

namespace MindFormal.OwnNoiseToolkit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Real-time extension of the original full-past filtration. Negative
times retain the initial information, including the random preparation. -/
def realFiltration (F : Filtration ℝ≥0 mΩ) : Filtration ℝ mΩ where
  seq t := F t.toNNReal
  mono' _ _ h := F.mono (Real.toNNReal_le_toNNReal h)
  le' t := F.le t.toNNReal

theorem realFiltration_negative (t : ℝ) (ht : t ≤ 0) :
    realFiltration F t = realFiltration F 0 := by
  simp [realFiltration, Real.toNNReal_of_nonpos ht]

omit [IsProbabilityMeasure μ] in
theorem realFiltration_complete
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (s : Set Ω) (hs : μ s = 0) : MeasurableSet[realFiltration F 0] s := by
  change MeasurableSet[F ((0 : ℝ).toNNReal)] s
  have hzero : (0 : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos le_rfl
  exact (congrArg (fun t : ℝ≥0 ↦ @MeasurableSet Ω (F t) s) hzero).mpr
    (complete s hs)

/-- The published Brownian object is constructed from the original source
on its existing initial full-measure set, using completion already required
by the native solver. Its preparation and common filtration are retained. -/
def publishedSource (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) (j : J) :
    LevyStochCalc.Brownian.BrownianMotion μ :=
  LevyStochCalc.Brownian.BrownianMotion.ofIsPreBrownianReal
    ((ScalarExit.continuous_ground hB complete).brownian j).toIsPreBrownianReal
    (fun t ↦ (hB.continuousSources_adapted complete j t).mono (F.le t) le_rfl)
    (fun ω ↦ (BrownianFiltration.continuousSources B ω j).continuous)

theorem publishedSource_W (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (j : J) (t : ℝ) (ω : Ω) :
    (publishedSource hB complete j).W t ω =
      BrownianFiltration.continuousSources B ω j t.toNNReal := by
  simp only [publishedSource, LevyStochCalc.Brownian.BrownianMotion.ofIsPreBrownianReal,
    LevyStochCalc.Brownian.realTime, BrownianFiltration.continuousSources_zero, sub_zero]

theorem publishedSource_original (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) :
    ∀ᵐ ω ∂μ, ∀ j (t : ℝ≥0), (publishedSource hB complete j).W t ω = B j t ω := by
  filter_upwards [hB.continuousSources_eq] with ω h j t
  rw [publishedSource_W]
  simpa using h j t

private theorem increment_comap_le (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (j : J) {s t : ℝ} (hst : s ≤ t) :
    MeasurableSpace.comap
      (fun ω ↦ (publishedSource hB complete j).W t ω -
        (publishedSource hB complete j).W s ω) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ fun p : J × ℝ≥0 ↦
        BrownianFiltration.continuousSources B ω p.1 (s.toNNReal + p.2) -
          BrownianFiltration.continuousSources B ω p.1 s.toNNReal) inferInstance := by
  simp_rw [publishedSource_W]
  have hst' := Real.toNNReal_le_toNNReal hst
  have heq : (fun ω ↦ BrownianFiltration.continuousSources B ω j t.toNNReal -
      BrownianFiltration.continuousSources B ω j s.toNNReal) =
      (fun p : J × ℝ≥0 → ℝ ↦ p (j, t.toNNReal - s.toNNReal)) ∘
        (fun ω ↦ fun p : J × ℝ≥0 ↦
          BrownianFiltration.continuousSources B ω p.1 (s.toNNReal + p.2) -
            BrownianFiltration.continuousSources B ω p.1 s.toNNReal) := by
    funext ω
    simp only [Function.comp_apply, add_tsub_cancel_of_le hst']
  rw [heq]
  rw [← MeasurableSpace.comap_comp]
  have hm : Measurable (fun p : J × ℝ≥0 → ℝ ↦
      p (j, t.toNNReal - s.toNNReal)) := measurable_pi_apply _
  exact MeasurableSpace.comap_mono hm.comap_le

/-- Every driver is Brownian against the SAME original full-past filtration;
the natural filtration of an individual coordinate is not substituted. -/
theorem publishedSource_filtration (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s) (j : J) :
    LevyStochCalc.Brownian.IsBrownianFiltration
      (publishedSource hB complete j) (realFiltration F) where
  measurable t := by
    have h := hB.continuousSources_adapted complete j t.toNNReal
    change Measurable[F t.toNNReal] ((publishedSource hB complete j).W t)
    rw [show (publishedSource hB complete j).W t =
      (fun ω ↦ BrownianFiltration.continuousSources B ω j t.toNNReal) from
        funext (publishedSource_W hB complete j t)]
    exact h
  indep_future s _ := by
    apply indep_of_indep_of_le_right
      ((ScalarExit.continuous_ground hB complete).future_independent s.toNNReal)
    exact iSup₂_le fun t ht ↦ increment_comap_le hB complete j ht.le

/-- An injectively indexed finite basis retains the original independent
drivers, while arbitrary loading rows may correlate the state coordinates. -/
def publishedFamily (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    {d : ℕ} (basis : Fin d → J) (hbasis : Function.Injective basis) :
    LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion μ d where
  W i := publishedSource hB complete (basis i)
  components_independent := by
    simp_rw [publishedSource_W]
    have hi := iIndepFun.precomp hbasis
      (ScalarExit.continuous_ground hB complete).joint_independent
    exact hi.comp (fun _ (p : ℝ≥0 → ℝ) (t : ℝ) ↦ p t.toNNReal)
      (fun _ ↦ Measurable.of_eval fun (t : ℝ) ↦ measurable_pi_apply t.toNNReal)
  joint_continuous_paths := Eventually.of_forall fun ω ↦ by
    simp_rw [publishedSource_W]
    exact continuous_pi fun i ↦
      (BrownianFiltration.continuousSources B ω (basis i)).continuous.comp
        continuous_real_toNNReal

end
end MindFormal.OwnNoiseToolkit
