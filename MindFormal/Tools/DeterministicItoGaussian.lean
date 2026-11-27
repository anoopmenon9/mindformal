import MindFormal.Tools.ItoMultiplication
import MindFormal.Tools.GaussianStationarity
import MathFin.Foundations.WienerIntegralGaussian
set_option linter.style.header false

/-!
Deterministic time integrands in the ground's predictable space, and identification of their
common-filtration Itô integral with the scalar Wiener integral. The identification, rather than
an assumed Gaussian innovation, is what permits Gaussian transition laws for held coordinates.
-/
namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace ItoFiltration
open MathFin.WienerIntegralL2
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- Time is measurable for the predictable sigma algebra. -/
theorem predictable_fst : Measurable[ℱ.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  exact (StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (show StronglyAdapted ℱ (fun t _ω ↦ t) from fun _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ continuous_id.continuousWithinAt)).measurable

/-- Under a probability sample measure, projection from the predictable measure preserves
Lebesgue measure on the horizon. -/
theorem predictable_fst_preserving [IsProbabilityMeasure μ] (T : ℝ≥0) :
    @MeasurePreserving _ _ ℱ.predictable _ Prod.fst (predMeasure ℱ μ T)
      (MathFin.ItoIntegralCLM.timeMeasure_T T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine ⟨predictable_fst, ?_⟩
  ext A hA
  rw [Measure.map_apply predictable_fst hA, predMeasure,
    trim_measurableSet_eq _ (predictable_fst hA)]
  rw [show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set Ω) by ext; simp]
  rw [Measure.prod_prod, measure_univ, mul_one]

/-- The nonnegative time axis on `(0,T]` maps to the ordinary real time axis. -/
theorem time_coe_preserving (T : ℝ≥0) :
    MeasurePreserving NNReal.toReal (MathFin.ItoIntegralCLM.timeMeasure_T T)
      (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := by
  have he := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  refine ⟨he.measurable, ?_⟩
  have himg : NNReal.toReal '' Set.Ioc 0 T = Set.Ioc (0 : ℝ) (T : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    · rintro ⟨hx, hxT⟩
      exact ⟨⟨x, hx.le⟩, ⟨by exact_mod_cast hx, by exact_mod_cast hxT⟩, rfl⟩
  rw [MathFin.ItoIntegralCLM.timeMeasure_T, MathFin.ItoIntegralL2.timeMeasure,
    he.restrict_comap, himg, he.map_comap,
    Measure.restrict_restrict he.measurableSet_range]
  congr 1
  exact Set.inter_eq_right.mpr fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩

/-- Real time projection preserves the horizon measure. -/
theorem time_projection_preserving [IsProbabilityMeasure μ] (T : ℝ≥0) :
    @MeasurePreserving _ _ ℱ.predictable _ (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ))
      (predMeasure ℱ μ T) (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact (time_coe_preserving T).comp (predictable_fst_preserving T)

/-- Isometric lift of a deterministic time integrand to the ground's predictable space. -/
def deterministicLp [IsProbabilityMeasure μ] (T : ℝ≥0) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) →ₗᵢ[ℝ]
      Lp ℝ 2 (predMeasure ℱ μ T) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (time_projection_preserving T)

/-- The lifted class is the same function of time, independently of the sample. -/
theorem coeFn_deterministicLp [IsProbabilityMeasure μ] (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    ⇑(deterministicLp (ℱ := ℱ) (μ := μ) T f) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ f (z.1 : ℝ) :=
  Lp.coeFn_compMeasurePreserving f (time_projection_preserving T)


/-- A lifted interval indicator is the native elementary predictable process. -/
theorem deterministicLp_stepIndicator [IsProbabilityMeasure μ] (T : ℝ≥0)
    (i : StepIndex T) :
    deterministicLp (ℱ := ℱ) (μ := μ) T (stepIndicatorLp T i) =
      emb μ T (elementary (C := 1) i.2.1 i.2.2 (fun _ ↦ (1 : ℝ)) measurable_const
        (fun _ ↦ by simp)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hi : ⇑(stepIndicatorLp T i) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))]
      i.interval.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
  apply Lp.ext
  filter_upwards [coeFn_deterministicLp (ℱ := ℱ) (μ := μ) T (stepIndicatorLp T i),
    (time_projection_preserving (ℱ := ℱ) (μ := μ) T).quasiMeasurePreserving.ae hi,
    coeFn_emb (μ := μ) T (elementary (ℱ := ℱ) (C := 1) i.2.1 i.2.2
      (fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by simp))] with z hz hi' he
  rw [hz, he, uncurry_elementary]
  rw [hi']
  simp only [Set.indicator_apply, StepIndex.interval, StepIndex.lo, StepIndex.hi,
    Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]

/-- Identification on one deterministic interval. -/
theorem ito_deterministic_stepIndicator [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0) (i : StepIndex T) :
    ito hB j T (deterministicLp T (stepIndicatorLp T i)) =
      wienerIncrementLp (B j) (hB.brownian j).toIsPreBrownianReal i := by
  rw [deterministicLp_stepIndicator]
  apply Lp.ext
  filter_upwards [itoAt_elementary (C := 1) hB j i.2.1 i.2.2
      (fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by simp) T,
    (memLp_increment_two (hB.brownian j).toIsPreBrownianReal i).coeFn_toLp] with ω hω hW
  simp only [min_eq_left i.2.2, min_eq_left (i.2.1.trans i.2.2), one_mul] at hω
  exact hω.trans hW.symm

/-- The ground's common-filtration integral of every deterministic L² integrand is exactly
its scalar Wiener integral. No independence of the other source information is assumed away. -/
theorem ito_deterministic_eq_wiener [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    ito hB j T (deterministicLp T f) =
      wienerIntegralLp (B j) (hB.brownian j).toIsPreBrownianReal T f := by
  refine (stepAssembly_denseRange T).induction_on f
    (isClosed_eq ((ito hB j T).continuous.comp (deterministicLp T).continuous)
      (wienerIntegralLp (B j) (hB.brownian j).toIsPreBrownianReal T).continuous) ?_
  intro x
  rw [wienerIntegralLp_stepAssembly]
  simp only [stepAssembly, wienerAssembly, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun y ↦ x i • y)
    (ito_deterministic_stepIndicator hB j T i)

/-- Gaussian law of the actual common-filtration integral of a deterministic integrand. -/
theorem ito_deterministic_map_gaussian [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    μ.map (ito hB j T (deterministicLp T f)) = gaussianReal 0 (‖f‖ ^ 2).toNNReal := by
  rw [ito_deterministic_eq_wiener]
  exact wienerIntegralLp_map_eq_gaussianReal (hB.brownian j).toIsPreBrownianReal T f


/-- The deterministic integral is measurable, up to a null set, with respect to any smaller
sigma algebra which knows the source increments. This follows by closedness of its L² subspace. -/
theorem wienerIntegral_aestronglyMeasurable [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W μ) (T : ℝ≥0)
    (hinc : ∀ a b : ℝ≥0, AEStronglyMeasurable[m] (fun ω ↦ W b ω - W a ω) μ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    AEStronglyMeasurable[m] (wienerIntegralLp W hW T f) μ := by
  refine (stepAssembly_denseRange T).induction_on f
    ((isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := μ) hm).preimage
      (wienerIntegralLp W hW T).continuous) ?_
  intro x
  rw [wienerIntegralLp_stepAssembly]
  refine AEStronglyMeasurable.congr ?_ (wienerAssembly_coeFn hW T x).symm
  induction x.support using Finset.induction_on with
  | empty =>
    simpa using (aestronglyMeasurable_const : AEStronglyMeasurable[m] (fun _ : Ω ↦ (0 : ℝ)) μ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hinc a.1.1 a.1.2).const_smul (x a)).add ih

/-- The actual deterministic integral is independent of an arbitrary entering value known
at time zero. The filtration may contain additional sources and random initial information. -/
theorem ito_deterministic_indep_start [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0)
    {S : Type*} [MeasurableSpace S] {X : Ω → S} (hX : Measurable[ℱ 0] X)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    IndepFun X (ito hB j T (deterministicLp T f)) μ := by
  rw [ito_deterministic_eq_wiener]
  let Y : Ω → J × ℝ≥0 → ℝ := fun ω p ↦ B p.1 (0 + p.2) ω - B p.1 0 ω
  let m := MeasurableSpace.comap Y inferInstance
  let : MeasurableSpace Ω := mΩ
  have hY : Measurable[mΩ] Y := Measurable.of_eval fun p ↦
    (hB.measurable p.1 (0 + p.2)).sub (hB.measurable p.1 0)
  have hinc (a b : ℝ≥0) : AEStronglyMeasurable[m]
      (fun ω ↦ B j b ω - B j a ω) μ := by
    have he (t : ℝ≥0) : Measurable[m] (fun ω ↦ Y ω (j,t)) :=
      (measurable_pi_apply (j,t)).comp (show Measurable[m] Y from
        Measurable.of_comap_le le_rfl)
    have h := (he b).sub (he a)
    convert h.stronglyMeasurable.aestronglyMeasurable using 1
    funext ω
    simp only [Y, zero_add, Pi.sub_apply]
    ring
  have hm := wienerIntegral_aestronglyMeasurable (mΩ := mΩ) (m := m) hY.comap_le
    (hB.brownian j).toIsPreBrownianReal T hinc f
  have hi : IndepFun X (hm.mk _) μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (hB.future_independent 0) hX.comap_le)
      hm.measurable_mk.comap_le
  exact hi.congr (ae_eq_refl X) hm.ae_eq_mk.symm


/-- Independent sources give independent deterministic integrals, even when their integrands
differ. Independence is proved by closure of source-path measurable L² classes. -/
theorem ito_deterministic_iIndep [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    iIndepFun (fun j ↦ (ito hB j T (deterministicLp T (f j)) : Ω → ℝ)) μ := by
  let m : J → MeasurableSpace Ω := fun j ↦
    MeasurableSpace.comap (fun ω t ↦ B j t ω) inferInstance
  have hm (j : J) : AEStronglyMeasurable[m j]
      (ito hB j T (deterministicLp T (f j))) μ := by
    rw [ito_deterministic_eq_wiener]
    have he : Measurable (fun ω t ↦ B j t ω) := Measurable.of_eval (hB.measurable j)
    apply wienerIntegral_aestronglyMeasurable he.comap_le (hB.brownian j).toIsPreBrownianReal
    intro a b
    have hev (t : ℝ≥0) : Measurable[m j] (B j t) :=
      (measurable_pi_apply t).comp (show Measurable[m j] (fun ω t ↦ B j t ω) from
        Measurable.of_comap_le le_rfl)
    exact ((hev b).sub (hev a)).stronglyMeasurable.aestronglyMeasurable
  have hind : iIndepFun (fun j ↦ (hm j).mk _) μ := by
    rw [iIndepFun_iff_iIndep]
    apply iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ _).mp hB.joint_independent)
    intro j
    exact (hm j).measurable_mk.comap_le
  exact hind.congr fun j ↦ (hm j).ae_eq_mk.symm

/-- The sum of the actual deterministic integrals over the whole joint source family is
Gaussian. Each deterministic time loading may be different. -/
theorem itoVec_deterministic_hasGaussianLaw [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))) :
    HasGaussianLaw (itoVec hB T (fun j ↦ deterministicLp T (f j))) μ := by
  have hl (j : J) : HasGaussianLaw (ito hB j T (deterministicLp T (f j))) μ := by
    have h : HasLaw (ito hB j T (deterministicLp T (f j)))
        (gaussianReal 0 (‖f j‖ ^ 2).toNNReal) μ :=
      ⟨(Lp.aestronglyMeasurable _).aemeasurable, ito_deterministic_map_gaussian hB j T (f j)⟩
    exact h.hasGaussianLaw
  have hj := iIndepFun.hasGaussianLaw hl (ito_deterministic_iIndep hB T f)
  let L : (J → ℝ) →L[ℝ] ℝ := ∑ j, ContinuousLinearMap.proj j
  have hs := hj.map L
  have he : (itoVec hB T (fun j ↦ deterministicLp T (f j)) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ L (fun j ↦ ito hB j T (deterministicLp T (f j)) ω) := by
    simpa only [itoVec, L, sum_apply, ContinuousLinearMap.proj_apply]
      using Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ ito hB j T (deterministicLp T (f j)))
  exact hs.congr he.symm

/-- A scalar affine transition driven by the actual common-filtration integral preserves
its Gaussian entering law when the variance balances. This discharges the innovation-law
and entering-independence steps of a held OU comparison. -/
theorem ito_deterministic_affine_stationary [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0)
    {X : Ω → ℝ} (hX : Measurable[ℱ 0] X) {m a : ℝ} {v : ℝ≥0}
    (hlaw : HasLaw X (gaussianReal m v) μ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))))
    (hv : NNReal.mk (a ^ 2) (sq_nonneg a) * v + (‖f‖ ^ 2).toNNReal = v) :
    HasLaw (fun ω ↦ a * X ω + ((1 - a) * m + ito hB j T (deterministicLp T f) ω))
      (gaussianReal m v) μ := by
  have hI : HasLaw (ito hB j T (deterministicLp T f))
      (gaussianReal 0 (‖f‖ ^ 2).toNNReal) μ :=
    ⟨(Lp.aestronglyMeasurable _).aemeasurable, ito_deterministic_map_gaussian hB j T f⟩
  have hY : HasLaw (fun ω ↦ (1 - a) * m + ito hB j T (deterministicLp T f) ω)
      (gaussianReal ((1 - a) * m) (‖f‖ ^ 2).toNNReal) μ := by
    simpa only [zero_add] using gaussianReal_const_add hI ((1 - a) * m)
  exact gaussian_affine_stationary hlaw hY
    ((ito_deterministic_indep_start hB j T hX f).comp measurable_id
      (show Measurable (fun x : ℝ ↦ (1-a)*m+x) by fun_prop)) hv

end ItoFiltration
end
end MindFormal
