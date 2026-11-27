import MindFormal.Tools.BrownianReflectionPrinciple
import MindFormal.Tools.A695LearningValue.StartOULaw
import MindFormal.Tools.DeterministicBrownianShift.FiniteEnergyControl
import MindFormal.Tools.DeterministicBrownianShift.ContinuousPath
import MindFormal.Tools.A699Shared.ScalarChange
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! G10, SW13: the straight-boundary crossing law of a Brownian motion. The
Cameron–Martin likelihood of the linear control turns the drifted crossing into
a tilted functional of the driftless path, and the joint reflection at the first
hit evaluates that functional as two Gaussian tails. -/

namespace MindFormal.A739PassageEvaluation
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open MindFormal.A695LearningValue (upperNormal gaussian_scaled_tail)
open MindFormal.DeterministicBrownianShift MindFormal.DeterministicBrownianShift.Joint
open MathFin.WienerIntegralL2 (stepIndicatorLp StepIndex)
open MindFormal.A699Shared (loadedCompactPath loadedCompactPath_measurable compactFirstHit
  compactFirstHit_measurable compactFirstHit_horizon_iff)
open scoped NNReal ENNReal

/-- SW13's straight-boundary probability `𝓗(ℓ₀, ℓ, υ)`. -/
def lineCross (ℓ0 ℓ υ : ℝ) : ℝ :=
  upperNormal ((ℓ0 + ℓ * υ) / Real.sqrt υ) +
    Real.exp (-2 * ℓ0 * ℓ) * upperNormal ((ℓ0 - ℓ * υ) / Real.sqrt υ)

theorem gaussianPDFReal_tilt {υ : ℝ≥0} (hυ : υ ≠ 0) (ℓ y : ℝ) :
    gaussianPDFReal 0 υ y * Real.exp (-ℓ * y - ℓ ^ 2 * υ / 2) =
      gaussianPDFReal (-(ℓ * υ)) υ y := by
  have hv : (υ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hυ
  simp only [gaussianPDFReal]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The exponential tilt of a centered Gaussian tail. -/
theorem gaussian_tilt_tail {υ : ℝ≥0} (hυ : υ ≠ 0) (a ℓ : ℝ) :
    ∫ y, (Ici a).indicator (fun y ↦ Real.exp (-ℓ * y - ℓ ^ 2 * υ / 2)) y
      ∂(gaussianReal 0 υ) = (gaussianReal 0 υ).real (Ici (a + ℓ * υ)) := by
  rw [integral_gaussianReal_eq_integral_smul hυ]
  have hpt : (fun y ↦ gaussianPDFReal 0 υ y •
      (Ici a).indicator (fun y ↦ Real.exp (-ℓ * y - ℓ ^ 2 * υ / 2)) y) =
      (Ici a).indicator (gaussianPDFReal (-(ℓ * υ)) υ) := by
    funext y
    by_cases hy : y ∈ Ici a
    · simp only [indicator_of_mem hy, smul_eq_mul]
      exact gaussianPDFReal_tilt hυ ℓ y
    · simp only [indicator_of_notMem hy, smul_zero]
  rw [hpt, integral_indicator measurableSet_Ici]
  have hm : gaussianReal (-(ℓ * υ)) υ = (gaussianReal 0 υ).map (· + -(ℓ * υ)) := by
    rw [gaussianReal_map_add_const, zero_add]
  have h1 : (gaussianReal (-(ℓ * υ)) υ).real (Ici a) =
      ∫ y in Ici a, gaussianPDFReal (-(ℓ * υ)) υ y := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ hυ, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ici fun y _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rw [← h1, hm, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  congr 1
  ext y
  simp only [mem_preimage, mem_Ici]
  constructor <;> intro h <;> linarith

theorem sqrt_sq_toNNReal (υ : ℝ≥0) : ((Real.sqrt υ) ^ 2).toNNReal = υ := by
  rw [Real.sq_sqrt υ.coe_nonneg, Real.toNNReal_coe]

theorem gaussian_tail_upperNormal {υ : ℝ≥0} (hυ : υ ≠ 0) (z : ℝ) :
    (gaussianReal 0 υ).real (Ici z) = upperNormal (z / Real.sqrt υ) := by
  have hs : 0 < Real.sqrt υ := Real.sqrt_pos.mpr (lt_of_le_of_ne υ.coe_nonneg
    (Ne.symm (NNReal.coe_ne_zero.mpr hυ)))
  have h := gaussian_scaled_tail hs z
  rwa [sqrt_sq_toNNReal] at h

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ}

/-- The tilted hit functional of a Brownian source, evaluated by the joint
reflection at the capped first hit: `E[e^{-ℓ W_υ - ℓ²υ/2}; max W ≥ a] = 𝓗(a, ℓ, υ)`. -/
theorem tilted_hit_integral (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {a : ℝ} (ha : 0 ≤ a) {T : ℝ≥0} (hT : T ≠ 0)
    (ℓ : ℝ) :
    ∫ ω, {ω | ∃ t ≤ T, a ≤ B () t ω}.indicator
      (fun ω ↦ Real.exp (-ℓ * B () T ω - ℓ ^ 2 * T / 2)) ω ∂μ = lineCross a ℓ T := by
  let φ : ℝ → ℝ := fun y ↦ Real.exp (-ℓ * y - ℓ ^ 2 * T / 2)
  let τ := cappedLevelHit (B ()) a T
  have hτ := isStoppingTime_cappedLevelHit (hB.adapted ()) hc a T
  let R : Ω → ℝ := fun ω ↦ BrownianFiltration.reflectAt B (τ ω) ω () T
  have hRm : AEMeasurable R μ := ((hB.aemeasurable_randomTime ()
      (measurable_const.min (BrownianFiltration.measurable_finiteTime hτ))).const_mul 2).sub
      (hB.measurable () T).aemeasurable
  have hW : HasLaw (B () T) (gaussianReal 0 T) μ := (hB.brownian ()).hasLaw_eval T
  have hR : HasLaw R (gaussianReal 0 T) μ :=
    ⟨hRm, by rw [hB.map_reflect_stopping_eval hτ () T]; exact hW.map_eq⟩
  let g1 : ℝ → ℝ := (Ici a).indicator φ
  let g2 : ℝ → ℝ := (Ioi a).indicator fun y ↦ φ (2 * a - y)
  have hφi : Integrable φ (gaussianReal 0 T) := by
    have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := T) (-ℓ)).mul_const
      (Real.exp (-(ℓ ^ 2 * T / 2)))
    refine h.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [φ, ← Real.exp_add]
    ring_nf
  have hψi : Integrable (fun y ↦ φ (2 * a - y)) (gaussianReal 0 T) := by
    have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := T) ℓ).mul_const
      (Real.exp (-ℓ * (2 * a) - ℓ ^ 2 * T / 2))
    refine h.congr (Eventually.of_forall fun y ↦ ?_)
    simp only [φ, ← Real.exp_add]
    ring_nf
  have hg1 : Integrable (fun ω ↦ g1 (B () T ω)) μ :=
    hW.integrable_comp (hφi.indicator measurableSet_Ici)
  have hg2 : Integrable (fun ω ↦ g2 (R ω)) μ :=
    hR.integrable_comp (hψi.indicator measurableSet_Ioi)
  -- the pointwise split of the hit indicator
  have hsplit : (fun ω ↦ {ω | ∃ t ≤ T, a ≤ B () t ω}.indicator
      (fun ω ↦ Real.exp (-ℓ * B () T ω - ℓ ^ 2 * T / 2)) ω) =ᵐ[μ]
      fun ω ↦ g1 (B () T ω) + g2 (R ω) := by
    filter_upwards [(hB.brownian ()).eval_zero_ae_eq_zero] with ω h0
    have h0a : B () 0 ω ≤ a := h0 ▸ ha
    have hRe : R ω = 2 * B () (τ ω) ω - B () T ω := by
      simp only [R, BrownianFiltration.reflectAt]
      rw [min_eq_right (cappedLevelHit_le (B ()) a T ω)]
    by_cases hh : ∃ t ≤ T, a ≤ B () t ω
    · have hcon : B () (τ ω) ω = a := cappedLevelHit_contact (hc ω) h0a hh
      rw [indicator_of_mem (show ω ∈ {ω | ∃ t ≤ T, a ≤ B () t ω} from hh)]
      by_cases hT' : a ≤ B () T ω
      · have h1 : g1 (B () T ω) = φ (B () T ω) :=
          indicator_of_mem (show B () T ω ∈ Ici a from hT') _
        have h2 : g2 (R ω) = 0 := indicator_of_notMem (by
          simp only [mem_Ioi, hRe, hcon, not_lt]; linarith) _
        rw [h1, h2, add_zero]
      · have h1 : g1 (B () T ω) = 0 := indicator_of_notMem (by simpa using hT') _
        have h2 : g2 (R ω) = φ (2 * a - R ω) := indicator_of_mem (by
          simp only [mem_Ioi, hRe, hcon]; linarith [lt_of_not_ge hT']) _
        rw [h1, h2, zero_add, hRe, hcon]
        simp only [φ]
        congr 1
        ring
    · rw [indicator_of_notMem (show ω ∉ {ω | ∃ t ≤ T, a ≤ B () t ω} from hh)]
      have hτT : τ ω = T := cappedLevelHit_eq_of_no_hit (hc ω) hh
      have hlt : B () T ω < a := lt_of_not_ge fun h ↦ hh ⟨T, le_rfl, h⟩
      have h1 : g1 (B () T ω) = 0 := indicator_of_notMem (by simpa using hlt) _
      have h2 : g2 (R ω) = 0 := indicator_of_notMem (by
        simp only [mem_Ioi, hRe, hτT, not_lt]; linarith) _
      rw [h1, h2, add_zero]
  rw [integral_congr_ae hsplit, integral_add hg1 hg2]
  have hT1 : ∫ ω, g1 (B () T ω) ∂μ = upperNormal ((a + ℓ * T) / Real.sqrt T) := by
    have hm : AEStronglyMeasurable g1 (μ.map (B () T)) := by
      rw [hW.map_eq]; exact (hφi.indicator measurableSet_Ici).aestronglyMeasurable
    rw [← integral_map hW.aemeasurable hm, hW.map_eq, gaussian_tilt_tail hT,
      gaussian_tail_upperNormal hT]
  have hT2 : ∫ ω, g2 (R ω) ∂μ =
      Real.exp (-2 * a * ℓ) * upperNormal ((a - ℓ * T) / Real.sqrt T) := by
    have hm : AEStronglyMeasurable g2 (μ.map R) := by
      rw [hR.map_eq]; exact (hψi.indicator measurableSet_Ioi).aestronglyMeasurable
    rw [← integral_map hRm hm, hR.map_eq]
    have : NullSingletonClass (gaussianReal (0 : ℝ) T) :=
      nullSingletonClass_gaussianReal (μ := 0) hT
    have he : g2 =ᵐ[gaussianReal 0 T] fun y ↦ Real.exp (-2 * a * ℓ) *
        (Ici a).indicator (fun y ↦ Real.exp (-(-ℓ) * y - (-ℓ) ^ 2 * T / 2)) y := by
      have hn : ∀ᵐ y ∂(gaussianReal 0 T), y ≠ a := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hn] with y hy
      by_cases hya : a < y
      · rw [show g2 y = φ (2 * a - y) from indicator_of_mem (show y ∈ Ioi a from hya) _,
          indicator_of_mem (show y ∈ Ici a from hya.le)]
        simp only [φ, ← Real.exp_add]
        congr 1
        ring
      · have hya' : y < a := lt_of_le_of_ne (le_of_not_gt hya) hy
        rw [show g2 y = 0 from indicator_of_notMem (show y ∉ Ioi a from hya) _,
          indicator_of_notMem (show y ∉ Ici a by simpa using hya'), mul_zero]
    rw [integral_congr_ae he, integral_const_mul, gaussian_tilt_tail hT,
      gaussian_tail_upperNormal hT]
    congr 2
    ring
  rw [hT1, hT2]
  rfl

/-- The Cameron–Martin likelihood of the linear control `ℓ t` is `ℓ W_υ`. -/
theorem linear_control_likelihood (hB : BrownianFiltration μ ℱ B) (υ : ℝ≥0) (ℓ : ℝ)
    (hL2 : ∀ j, MemLp (deriv ((fun (_ : Unit) (t : ℝ) ↦ ℓ * t) j)) 2
      (volume.restrict (Ioc (0 : ℝ) (υ : ℝ)))) :
    (linearIntegral hB υ (derivativeLp υ (fun _ t ↦ ℓ * t) hL2) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ℓ * B () υ ω := by
  have hd : deriv (fun t : ℝ ↦ ℓ * t) = fun _ ↦ ℓ := by
    funext s
    simp
  have he : derivativeLp υ (fun _ t ↦ ℓ * t) hL2 =
      ℓ • endpointIntegrand υ () (⟨υ, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic υ) := by
    funext j
    apply Lp.ext
    have hi : (endpointIntegrand υ () (⟨υ, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic υ) j : Lp ℝ 2 _) =
        stepIndicatorLp υ ⟨((0 : ℝ≥0), υ), bot_le, le_rfl⟩ := by
      simp [endpointIntegrand]
    have h3' : (stepIndicatorLp υ ⟨((0 : ℝ≥0), υ), bot_le, le_rfl⟩ : ℝ → ℝ) =ᵐ[volume.restrict
        (Ioc (0 : ℝ) (υ : ℝ))] (StepIndex.interval ⟨((0 : ℝ≥0), υ), bot_le, le_rfl⟩).indicator
          fun _ ↦ (1 : ℝ) := indicatorConstLp_coeFn
    filter_upwards [(hL2 j).coeFn_toLp,
      Lp.coeFn_smul ℓ
        (endpointIntegrand υ () (⟨υ, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic υ) j),
      hi ▸ h3',
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with s h1 h2 h3 h4
    change (derivativeLp υ (fun _ t ↦ ℓ * t) hL2 j : ℝ → ℝ) s = _
    rw [show (derivativeLp υ (fun _ t ↦ ℓ * t) hL2 j : ℝ → ℝ) =
      ((hL2 j).toLp (deriv (fun t ↦ ℓ * t)) : ℝ → ℝ) from rfl, h1, hd]
    rw [Pi.smul_apply] at h2 ⊢
    rw [h2, h3, indicator_of_mem (by
      simpa [StepIndex.interval, StepIndex.lo, StepIndex.hi] using h4), smul_eq_mul, mul_one]
  rw [he, map_smul]
  filter_upwards [Lp.coeFn_smul ℓ (linearIntegral hB υ
      (endpointIntegrand υ () (⟨υ, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic υ))),
    linearIntegral_endpoint hB υ () (⟨υ, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic υ)] with ω h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

/-- SW13 on a one-source filtered ground with continuous paths. -/
theorem line_cross_source (hB : BrownianFiltration μ ℱ B)
    (hc : ∀ ω, Continuous fun t ↦ B () t ω) {ℓ0 : ℝ} (hℓ0 : 0 ≤ ℓ0) (ℓ : ℝ)
    {υ : ℝ≥0} (hυ : υ ≠ 0) :
    μ.real {ω | ∃ z ≤ υ, ℓ0 + ℓ * z ≤ B () z ω} = lineCross ℓ0 ℓ υ := by
  let c : Unit → ℝ → ℝ := fun _ t ↦ ℓ * t
  have hac : ∀ j, AbsolutelyContinuousOnInterval (c j) 0 (υ : ℝ) := fun _ ↦
    ((contDiff_const.mul contDiff_id).contDiffOn).absolutelyContinuousOnInterval
  have h0 : ∀ j, c j 0 = 0 := fun _ ↦ by simp [c]
  have hd : ∀ j, deriv (c j) = fun _ ↦ ℓ := fun _ ↦ by
    funext s
    simp [c]
  have hL2 : ∀ j, MemLp (deriv (c j)) 2 (volume.restrict (Ioc (0 : ℝ) (υ : ℝ))) := fun j ↦ by
    rw [hd j]
    exact memLp_const ℓ
  have hlaw := absolutelyContinuous_corrected_paths_law hB υ c hac h0 hL2
  have hE : (∫ s in Ioc (0 : ℝ) (υ : ℝ), ∑ j, (deriv (c j) s) ^ 2) = ℓ ^ 2 * υ := by
    simp only [hd, Finset.univ_unique, Finset.sum_singleton]
    rw [setIntegral_const, Real.volume_real_Ioc_of_le υ.coe_nonneg, smul_eq_mul]
    ring
  rw [hE] at hlaw
  set X := (linearIntegral hB υ (derivativeLp υ c hL2) : Ω → ℝ) with hXdef
  have hX : X =ᵐ[μ] fun ω ↦ ℓ * B () υ ω := linear_control_likelihood hB υ ℓ hL2
  have hXm : Measurable X := (Lp.stronglyMeasurable _).measurable
  -- the path functional on the source paths
  let L := loadedCompactPath 1 υ
  let hitSet : Set (Unit → C(Icc (0 : ℝ≥0) υ, ℝ)) :=
    {p | compactFirstHit υ.coe_nonneg ℓ0 (L (p ())) ≤ υ}
  let endv : (Unit → C(Icc (0 : ℝ≥0) υ, ℝ)) → ℝ :=
    fun p ↦ L (p ()) ⟨υ, υ.coe_nonneg, le_rfl⟩
  let Φ : (Unit → C(Icc (0 : ℝ≥0) υ, ℝ)) → ℝ :=
    hitSet.indicator fun p ↦ Real.exp (-ℓ * endv p - ℓ ^ 2 * υ / 2)
  have hLm : Measurable fun p : Unit → C(Icc (0 : ℝ≥0) υ, ℝ) ↦ L (p ()) :=
    (loadedCompactPath_measurable 1 υ).comp (measurable_pi_apply ())
  have hhit : MeasurableSet hitSet :=
    measurableSet_le ((compactFirstHit_measurable _ ℓ0).comp hLm) measurable_const
  have hend : Measurable endv := (ContinuousMap.measurable_eval _).comp hLm
  have hΦ : Measurable Φ :=
    (Real.measurable_exp.comp ((hend.const_mul _).sub measurable_const)).indicator hhit
  have hid := (hlaw.comp hΦ).integral_eq
  simp only [Function.comp_def] at hid
  -- the drifted path, measurable on every sample
  let pathL : Ω → C(HorizonTime (υ : ℝ), ℝ) := fun ω ↦
    ⟨fun s ↦ B () ⟨s, s.2.1⟩ ω - ℓ * s,
      ((hc ω).comp (by fun_prop)).sub (continuous_const.mul continuous_subtype_val)⟩
  have hpm : Measurable pathL := ContinuousMap.measurable_iff_eval.mpr fun s ↦
    (hB.measurable () _).sub_const _
  let S := {ω | compactFirstHit υ.coe_nonneg ℓ0 (pathL ω) ≤ υ}
  have hSm : MeasurableSet S :=
    measurableSet_le ((compactFirstHit_measurable _ ℓ0).comp hpm) measurable_const
  have hSe : S = {ω | ∃ z ≤ υ, ℓ0 + ℓ * z ≤ B () z ω} := by
    ext ω
    simp only [S, mem_ofPred_eq, compactFirstHit_horizon_iff]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨⟨s, s.2.1⟩, by exact_mod_cast s.2.2, ?_⟩
      change ℓ0 ≤ B () ⟨s, s.2.1⟩ ω - ℓ * s at hs
      change ℓ0 + ℓ * s ≤ B () ⟨s, s.2.1⟩ ω
      linarith
    · rintro ⟨z, hz, hh⟩
      refine ⟨⟨z, z.coe_nonneg, by exact_mod_cast hz⟩, ?_⟩
      change ℓ0 ≤ B () ⟨(z : ℝ), z.coe_nonneg⟩ ω - ℓ * z
      have : (⟨(z : ℝ), z.coe_nonneg⟩ : ℝ≥0) = z := rfl
      rw [this]
      linarith
  -- left side: the tilted integral is the drifted crossing probability
  have hleft : ∫ ω, Φ (fun j ↦ sourcePaths hB υ ω j - controlPath υ c hac j)
      ∂(tilt μ X (ℓ ^ 2 * υ)) = μ.real {ω | ∃ z ≤ υ, ℓ0 + ℓ * z ≤ B () z ω} := by
    have hρm : Measurable fun ω ↦ ENNReal.ofReal (density X (ℓ ^ 2 * υ) ω) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hXm.sub_const _))
    rw [tilt, integral_withDensity_eq_integral_toReal_smul hρm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← hSe,
      ← integral_indicator_one hSm]
    apply integral_congr_ae
    filter_upwards [hX, common_source_version hB, (hB.brownian ()).eval_zero_ae_eq_zero]
      with ω hXω hsrc h0
    have hLe : L ((fun j ↦ sourcePaths hB υ ω j - controlPath υ c hac j) ()) = pathL ω := by
      ext s
      change 1 * ((continuousSource hB () ⟨s, s.2.1⟩ ω - c () (⟨s, s.2.1⟩ : ℝ≥0)) -
        (continuousSource hB () 0 ω - c () ((0 : ℝ≥0) : ℝ))) = B () ⟨s, s.2.1⟩ ω - ℓ * s
      rw [hsrc, hsrc, h0]
      simp [c]
    have hendv : endv (fun j ↦ sourcePaths hB υ ω j - controlPath υ c hac j) =
        B () υ ω - ℓ * υ := by
      change L ((fun j ↦ sourcePaths hB υ ω j - controlPath υ c hac j) ())
        ⟨υ, υ.coe_nonneg, le_rfl⟩ = _
      rw [hLe]
      rfl
    have hden : (ENNReal.ofReal (density X (ℓ ^ 2 * υ) ω)).toReal =
        Real.exp (ℓ * B () υ ω - ℓ ^ 2 * υ / 2) := by
      rw [ENNReal.toReal_ofReal (density_pos _ _ _).le, density, hXω]
    rw [hden, smul_eq_mul]
    simp only [Φ]
    by_cases hω : ω ∈ S
    · have hmem : (fun j ↦ sourcePaths hB υ ω j - controlPath υ c hac j) ∈ hitSet := by
        change compactFirstHit υ.coe_nonneg ℓ0
          (L ((fun j ↦ sourcePaths hB υ ω j - controlPath υ c hac j) ())) ≤ υ
        rw [hLe]
        exact hω
      rw [indicator_of_mem hmem, indicator_of_mem hω, hendv, ← Real.exp_add]
      simp only [Pi.one_apply]
      rw [← Real.exp_zero]
      congr 1
      ring
    · have hmem : (fun j ↦ sourcePaths hB υ ω j - controlPath υ c hac j) ∉ hitSet := by
        change ¬ compactFirstHit υ.coe_nonneg ℓ0
          (L ((fun j ↦ sourcePaths hB υ ω j - controlPath υ c hac j) ())) ≤ υ
        rw [hLe]
        exact hω
      rw [indicator_of_notMem hmem, indicator_of_notMem hω, mul_zero]
  -- right side: the driftless tilted hit functional
  have hright : ∫ ω, Φ (sourcePaths hB υ ω) ∂μ = lineCross ℓ0 ℓ υ := by
    rw [← tilted_hit_integral hB hc hℓ0 hυ ℓ]
    apply integral_congr_ae
    filter_upwards [common_source_version hB, (hB.brownian ()).eval_zero_ae_eq_zero]
      with ω hsrc h0
    have hLe : ∀ s : HorizonTime (υ : ℝ), L (sourcePaths hB υ ω ()) s = B () ⟨s, s.2.1⟩ ω := by
      intro s
      change 1 * (continuousSource hB () ⟨s, s.2.1⟩ ω - continuousSource hB () 0 ω) = _
      rw [hsrc, hsrc, h0]
      ring
    have hiff : sourcePaths hB υ ω ∈ hitSet ↔ ∃ t ≤ υ, ℓ0 ≤ B () t ω := by
      change compactFirstHit υ.coe_nonneg ℓ0 (L (sourcePaths hB υ ω ())) ≤ υ ↔ _
      rw [compactFirstHit_horizon_iff]
      simp only [hLe]
      constructor
      · rintro ⟨s, hs⟩
        exact ⟨⟨s, s.2.1⟩, by exact_mod_cast s.2.2, hs⟩
      · rintro ⟨z, hz, hh⟩
        exact ⟨⟨z, z.coe_nonneg, by exact_mod_cast hz⟩, hh⟩
    have hendv : endv (sourcePaths hB υ ω) = B () υ ω := hLe ⟨υ, υ.coe_nonneg, le_rfl⟩
    simp only [Φ]
    by_cases hω : ∃ t ≤ υ, ℓ0 ≤ B () t ω
    · rw [indicator_of_mem (hiff.mpr hω), indicator_of_mem (show ω ∈ {ω | ∃ t ≤ υ, ℓ0 ≤ B () t ω}
        from hω), hendv]
    · rw [indicator_of_notMem (mt hiff.mp hω), indicator_of_notMem (show ω ∉
        {ω | ∃ t ≤ υ, ℓ0 ≤ B () t ω} from hω)]
  rw [← hleft, hid, hright]

/-- SW13: every Brownian motion crosses the straight boundary `ℓ₀ + ℓ z` by time
`υ` with probability `𝓗(ℓ₀, ℓ, υ)`, for every `ℓ₀ ≥ 0`, real `ℓ` and `υ > 0`. -/
theorem line_cross {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X μ) {ℓ0 : ℝ} (hℓ0 : 0 ≤ ℓ0)
    (ℓ : ℝ) {υ : ℝ≥0} (hυ : υ ≠ 0) :
    μ.real {ω | ∃ z ≤ υ, ℓ0 + ℓ * z ≤ X z ω} = lineCross ℓ0 ℓ υ := by
  let Y := hX.toIsPreBrownianReal.mk X
  have hY := hX.toIsPreBrownianReal.isBrownianReal_mk
  have hB := BrownianFiltration.singleton_natural hY hX.toIsPreBrownianReal.measurable_mk
  have hp := line_cross_source hB (fun ω ↦ hX.toIsPreBrownianReal.continuous_mk ω) hℓ0 ℓ hυ
  refine (measureReal_congr ?_).trans hp
  filter_upwards [hX.mk_ae_forall_eq] with ω hω
  exact propext (by simp only [hω])

end
end MindFormal.A739PassageEvaluation
