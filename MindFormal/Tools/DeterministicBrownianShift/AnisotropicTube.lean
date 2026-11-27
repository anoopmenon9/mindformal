import MindFormal.Tools.DeterministicBrownianShift.FiniteEnergyControl
import MindFormal.Tools.BrownianAbsorption.Anisotropic
set_option linter.style.header false

/-! Exact finite-energy pricing of strict path rectangles with unequal
coordinate radii. The event is Borel in the joint continuous-path space. -/

namespace MindFormal.DeterministicBrownianShift.Joint
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω J : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- CT1 C6: the anisotropic continuous-path rectangle and the original
whole-source event agree on one common probability-one version event. Each
strict radius is preserved, including the terminal contact convention. -/
theorem source_anisotropic_version [Countable J] (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    {ω | ∀ j, ‖sourcePaths hB H ω j‖ < r j} =ᵐ[μ]
      {ω | ∀ j, ∀ t ≤ H, |B j t ω| < r j} := by
  filter_upwards [common_source_version hB] with ω hω
  apply propext
  constructor
  · intro h j t ht
    have hx := (ContinuousMap.norm_lt_iff _ (hr j)).mp (h j) ⟨t, bot_le, ht⟩
    change |continuousSource hB j t ω| < r j at hx
    rwa [hω] at hx
  · intro h j
    apply (ContinuousMap.norm_lt_iff _ (hr j)).mpr
    intro t
    change |continuousSource hB j t ω| < r j
    rw [hω]
    exact h j t t.2.2

/-- CT1 C6: the translated anisotropic path rectangle agrees with the
original Brownian event. The deterministic controls do not condition the
Brownian distribution on a future selection or future floor event. -/
theorem corrected_anisotropic_version [Countable J] (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    {ω | ∀ j, ‖correctedPaths hB H f ω j‖ < r j} =ᵐ[μ]
      {ω | ∀ j, ∀ t ≤ H, |B j t ω - primitive H f j t| < r j} := by
  filter_upwards [common_source_version hB] with ω hω
  apply propext
  constructor
  · intro h j t ht
    have hx := (ContinuousMap.norm_lt_iff _ (hr j)).mp (h j) ⟨t, bot_le, ht⟩
    change |continuousSource hB j t ω - primitive H f j t| < r j at hx
    rwa [hω] at hx
  · intro h j
    apply (ContinuousMap.norm_lt_iff _ (hr j)).mpr
    intro t
    change |continuousSource hB j t ω - primitive H f j t| < r j
    rw [hω]
    exact h j t t.2.2

variable [Fintype J] [IsProbabilityMeasure μ]

/-- CT1 C6: exact anisotropic centered survival product, squared and
priced by the full deterministic L² energy, bounds the original translated
path rectangle. Both the joint path law and its event mass are derived. -/
theorem translated_anisotropic_price (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    (∏ j, BrownianAbsorption.survivalSeries (BrownianAbsorption.ell (H : ℝ) (r j))) ^ 2 *
        Real.exp (-(energy H f : ℝ)) ≤
      μ.real {ω | ∀ j, ∀ t ≤ H, |B j t ω - primitive H f j t| < r j} := by
  let S : Set (J → C(Icc (0 : ℝ≥0) H, ℝ)) := {p | ∀ j, ‖p j‖ < r j}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_lt (measurable_pi_apply j).norm measurable_const
  let A := correctedPaths hB H f ⁻¹' S
  have hA : MeasurableSet A := hS.preimage (correctedPaths_measurable hB H f)
  have hf : HasLaw (linearIntegral hB H f) (gaussianReal 0 (energy H f)) μ := by
    simpa only [linearIntegral_eq] using integral_hasLaw hB H f
  have hsource : μ.real (sourcePaths hB H ⁻¹' S) =
      ∏ j, BrownianAbsorption.survivalSeries (BrownianAbsorption.ell (H : ℝ) (r j)) := by
    change (μ {ω | ∀ j, ‖sourcePaths hB H ω j‖ < r j}).toReal = _
    rw [measure_congr (source_anisotropic_version hB H r hr)]
    exact BrownianAbsorption.measure_anisotropic_eq_series
      (fun j ↦ hB.brownian j) hB.joint_independent hH r hr
  have hν : (tilt μ (linearIntegral hB H f) (energy H f)).real A =
      ∏ j, BrownianAbsorption.survivalSeries (BrownianAbsorption.ell (H : ℝ) (r j)) := by
    change ((tilt μ (linearIntegral hB H f) (energy H f)) A).toReal = _
    rw [(corrected_paths_law hB H f).measure_mem_eq hS]
    exact hsource
  have hp := tilt_event_price hf hA
  rw [hν] at hp
  have hversion : μ.real A =
      μ.real {ω | ∀ j, ∀ t ≤ H, |B j t ω - primitive H f j t| < r j} :=
    congrArg ENNReal.toReal
      (measure_congr (corrected_anisotropic_version hB H f r hr))
  rw [← hversion]
  have hz : Real.exp (-(energy H f : ℝ)) * Real.exp (energy H f : ℝ) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = Real.exp (-(energy H f : ℝ)) *
        (∏ j, BrownianAbsorption.survivalSeries
          (BrownianAbsorption.ell (H : ℝ) (r j))) ^ 2 := mul_comm _ _
    _ ≤ Real.exp (-(energy H f : ℝ)) * (Real.exp (energy H f : ℝ) * μ.real A) :=
      mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    _ = μ.real A := by rw [← mul_assoc, hz, one_mul]

/-- CT1 C6: the exact printed two-term product, with separate source
radii, is positive after squaring and paying the full L² energy, and bounds
the entire translated event. No independent shifted-coordinate law is assumed. -/
theorem translated_anisotropic_lower_bound (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    0 < (∏ j, BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) (r j))) ^ 2 *
        Real.exp (-(energy H f : ℝ)) ∧
      (∏ j, BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) (r j))) ^ 2 *
          Real.exp (-(energy H f : ℝ)) ≤
        μ.real {ω | ∀ j, ∀ t ≤ H, |B j t ω - primitive H f j t| < r j} := by
  have ha (j) := BrownianAbsorption.ell_pos
    (show (0 : ℝ) < H by exact_mod_cast hH) (hr j)
  have hp : 0 < ∏ j, BrownianAbsorption.lowerFactor
      (BrownianAbsorption.ell (H : ℝ) (r j)) :=
    Finset.prod_pos (fun j _ ↦ BrownianAbsorption.lowerFactor_pos (ha j))
  have hle := Finset.prod_le_prod₀
    (fun j (_ : j ∈ Finset.univ) ↦ (BrownianAbsorption.lowerFactor_pos (ha j)).le)
    (fun j (_ : j ∈ Finset.univ) ↦ BrownianAbsorption.lowerFactor_le_series (ha j))
  refine ⟨mul_pos (pow_pos hp 2) (Real.exp_pos _), ?_⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hle 2)
    (Real.exp_pos _).le).trans (translated_anisotropic_price hB hH f r hr)

/-- CT1 C6: absolutely continuous zero-start finite-energy controls
have the same unequal-radius price with the exact integral of the sum of
squared derivatives. FTC constructs every primitive and energy identification. -/
theorem absolutelyContinuous_anisotropic_lower_bound
    (hB : BrownianFiltration μ ℱ B) {H : ℝ≥0} (hH : 0 < H)
    (c : J → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (c j) 0 (H : ℝ))
    (h₀ : ∀ j, c j 0 = 0)
    (hc : ∀ j, MemLp (deriv (c j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    0 < (∏ j, BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) (r j))) ^ 2 *
        Real.exp (-(∫ s in Ioc (0 : ℝ) (H : ℝ), ∑ j, (deriv (c j) s) ^ 2)) ∧
      (∏ j, BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) (r j))) ^ 2 *
          Real.exp (-(∫ s in Ioc (0 : ℝ) (H : ℝ), ∑ j, (deriv (c j) s) ^ 2)) ≤
        μ.real {ω | ∀ j, ∀ t ≤ H, |B j t ω - c j (t : ℝ)| < r j} := by
  have he : {ω | ∀ j, ∀ t ≤ H,
      |B j t ω - primitive H (derivativeLp H c hc) j t| < r j} =
      {ω | ∀ j, ∀ t ≤ H, |B j t ω - c j (t : ℝ)| < r j} := by
    ext ω
    constructor <;> intro h j t ht
    · simpa only [primitive_derivative_eq H c hac h₀ hc j t ht] using h j t ht
    · simpa only [primitive_derivative_eq H c hac h₀ hc j t ht] using h j t ht
  have h := translated_anisotropic_lower_bound hB hH (derivativeLp H c hc) r hr
  rwa [he, derivative_energy_eq] at h

end
end MindFormal.DeterministicBrownianShift.Joint
