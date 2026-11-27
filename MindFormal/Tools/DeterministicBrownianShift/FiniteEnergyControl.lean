import MindFormal.Tools.DeterministicBrownianShift.TubePrice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
set_option linter.style.header false

/-! Absolutely continuous source controls are identified with the constructed
L² primitives by the fundamental theorem of calculus, rather than a supplied
path or covariance identification. -/

namespace MindFormal.DeterministicBrownianShift.Joint
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration

variable {J : Type*}

/-- 02.20 / 03.19: realize each source control's actual derivative in
the time-L² space using its finite-energy hold on the complete horizon. -/
def derivativeLp (H : ℝ≥0) (c : J → ℝ → ℝ)
    (hc : ∀ j, MemLp (deriv (c j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (j : J) : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
  (hc j).toLp (deriv (c j))

/-- 02.20 / 03.19: absolute continuity, zero start, and finite energy
identify the constructed primitive with the declared source control at every
compact-horizon time. The integral representation is a conclusion. -/
theorem primitive_derivative_eq (H : ℝ≥0) (c : J → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (c j) 0 (H : ℝ))
    (h₀ : ∀ j, c j 0 = 0)
    (hc : ∀ j, MemLp (deriv (c j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (j : J) (t : ℝ≥0) (ht : t ≤ H) :
    primitive H (derivativeLp H c hc) j t = c j (t : ℝ) := by
  have htR : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast ht
  have he := (ae_restrict_iff' measurableSet_Ioc).mp (hc j).coeFn_toLp
  have he' : (derivativeLp H c hc j : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (0 : ℝ) (t : ℝ))]
      deriv (c j) := (ae_restrict_iff' measurableSet_Ioc).mpr (he.mono fun s hs hst ↦
        hs ⟨hst.1, hst.2.trans htR⟩)
  unfold primitive
  rw [min_eq_left ht, integral_congr_ae he', ← intervalIntegral.integral_of_le t.coe_nonneg]
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le t.coe_nonneg, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl htR
  rw [((hac j).mono hsub).integral_deriv_eq_sub, h₀ j, sub_zero]

/-- 02.20 / 03.19: the source's absolutely continuous control restricted
to the compact horizon is a continuous path, with regularity derived from
absolute continuity and no all-time extension requirement. -/
def controlPath (H : ℝ≥0) (c : J → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (c j) 0 (H : ℝ)) (j : J) :
    C(Icc (0 : ℝ≥0) H, ℝ) :=
  ⟨fun t ↦ c j (t : ℝ≥0), (hac j).continuousOn.comp_continuous
    (NNReal.continuous_coe.comp continuous_subtype_val) (fun t ↦ by
      rw [uIcc_of_le H.coe_nonneg]
      exact ⟨(t : ℝ≥0).coe_nonneg, by exact_mod_cast t.2.2⟩)⟩

variable [Fintype J]

/-- 02.20 / 03.19: the joint likelihood energy is exactly the source's
integral of the sum of squared derivatives, with every coordinate charged
once and all L² representative changes justified almost everywhere. -/
theorem derivative_energy_eq (H : ℝ≥0) (c : J → ℝ → ℝ)
    (hc : ∀ j, MemLp (deriv (c j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) :
    (energy H (derivativeLp H c hc) : ℝ) =
      ∫ s in Ioc (0 : ℝ) (H : ℝ), ∑ j, (deriv (c j) s) ^ 2 := by
  rw [energy_coe]
  calc
    _ = ∑ j, ∫ s in Ioc (0 : ℝ) (H : ℝ), (deriv (c j) s) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hc j).coeFn_toLp] with s hs
      simp only [derivativeLp, hs, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = _ := (integral_finsetSum Finset.univ fun j _ ↦
      (memLp_two_iff_integrable_sq (hc j).aestronglyMeasurable).mp (hc j)).symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- 02.20 / 03.19: for every absolutely continuous zero-start control
of finite joint energy, the constructed likelihood translates the corrected
joint continuous compact path to the original Brownian path distribution.
The source control is identified by the fundamental theorem of calculus. -/
theorem absolutelyContinuous_corrected_paths_law (hB : BrownianFiltration μ ℱ B)
    (H : ℝ≥0) (c : J → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (c j) 0 (H : ℝ))
    (h₀ : ∀ j, c j 0 = 0)
    (hc : ∀ j, MemLp (deriv (c j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) :
    IdentDistrib (fun ω j ↦ sourcePaths hB H ω j - controlPath H c hac j)
      (sourcePaths hB H)
      (tilt μ (linearIntegral hB H (derivativeLp H c hc))
        (∫ s in Ioc (0 : ℝ) (H : ℝ), ∑ j, (deriv (c j) s) ^ 2)) μ := by
  have he : correctedPaths hB H (derivativeLp H c hc) =
      fun ω j ↦ sourcePaths hB H ω j - controlPath H c hac j := by
    funext ω j
    ext t
    change continuousSource hB j t ω - primitive H (derivativeLp H c hc) j t =
      continuousSource hB j t ω - c j (t : ℝ≥0)
    rw [primitive_derivative_eq H c hac h₀ hc j t t.2.2]
  have h := corrected_paths_law hB H (derivativeLp H c hc)
  rwa [he, derivative_energy_eq] at h

/-- 02.20 / 03.19: the exact translated-tube price for every source
absolutely continuous control with zero start and finite energy Q. The
continuous likelihood law, strict event, and exact Q are proved rather than
supplied; singular native loading is addressed only in the later transfer. -/
theorem absolutelyContinuous_tube_price (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) (c : J → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (c j) 0 (H : ℝ))
    (h₀ : ∀ j, c j 0 = 0)
    (hc : ∀ j, MemLp (deriv (c j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    {r : ℝ} (hr : 0 < r) :
    BrownianAbsorption.survivalSeries (BrownianAbsorption.ell (H : ℝ) r) ^
        (2 * Fintype.card J) *
        Real.exp (-(∫ s in Ioc (0 : ℝ) (H : ℝ), ∑ j, (deriv (c j) s) ^ 2)) ≤
      μ.real {ω | ∀ j, ∀ t ≤ H, |B j t ω - c j (t : ℝ)| < r} := by
  have he : {ω | ∀ j, ∀ t ≤ H,
      |B j t ω - primitive H (derivativeLp H c hc) j t| < r} =
      {ω | ∀ j, ∀ t ≤ H, |B j t ω - c j (t : ℝ)| < r} := by
    ext ω
    constructor <;> intro h j t ht
    · simpa only [primitive_derivative_eq H c hac h₀ hc j t ht] using h j t ht
    · simpa only [primitive_derivative_eq H c hac h₀ hc j t ht] using h j t ht
  have h := translated_tube_price hB hH (derivativeLp H c hc) hr
  rwa [he, derivative_energy_eq] at h

/-- 02.20 / 03.19: the source's printed two-term numerical price is
strictly positive and bounds the entire translated Brownian tube for every
absolutely continuous zero-start control with the exact finite joint energy. -/
theorem absolutelyContinuous_tube_lower_bound (hB : BrownianFiltration μ ℱ B)
    {H : ℝ≥0} (hH : 0 < H) (c : J → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (c j) 0 (H : ℝ))
    (h₀ : ∀ j, c j 0 = 0)
    (hc : ∀ j, MemLp (deriv (c j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    {r : ℝ} (hr : 0 < r) :
    0 < BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) r) ^
        (2 * Fintype.card J) *
        Real.exp (-(∫ s in Ioc (0 : ℝ) (H : ℝ), ∑ j, (deriv (c j) s) ^ 2)) ∧
      BrownianAbsorption.lowerFactor (BrownianAbsorption.ell (H : ℝ) r) ^
          (2 * Fintype.card J) *
          Real.exp (-(∫ s in Ioc (0 : ℝ) (H : ℝ), ∑ j, (deriv (c j) s) ^ 2)) ≤
        μ.real {ω | ∀ j, ∀ t ≤ H, |B j t ω - c j (t : ℝ)| < r} := by
  have hℓ := BrownianAbsorption.ell_pos (show (0 : ℝ) < H by exact_mod_cast hH) hr
  refine ⟨mul_pos (pow_pos (BrownianAbsorption.lowerFactor_pos hℓ) _) (Real.exp_pos _), ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (BrownianAbsorption.lowerFactor_pos hℓ).le
      (BrownianAbsorption.lowerFactor_le_series hℓ) _) (Real.exp_pos _).le).trans
    (absolutelyContinuous_tube_price hB hH c hac h₀ hc hr)

omit [Fintype J] in
/-- 02.20 / 03.19: the zero-horizon translated tube has probability
one for a positive radius and a zero-start source control. No spectral
parameter or reciprocal radius/horizon is formed in this separate branch. -/
theorem translated_tube_zero [Countable J] (hB : BrownianFiltration μ ℱ B) (c : J → ℝ → ℝ)
    (h₀ : ∀ j, c j 0 = 0) {r : ℝ} (hr : 0 < r) :
    μ {ω | ∀ j, ∀ t ≤ (0 : ℝ≥0), |B j t ω - c j (t : ℝ)| < r} = 1 := by
  have he : {ω | ∀ j, ∀ t ≤ (0 : ℝ≥0), |B j t ω - c j (t : ℝ)| < r} =ᵐ[μ] univ := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hB.brownian j).eval_zero_ae_eq_zero] with ω hω
    apply propext
    simp only [mem_univ, iff_true]
    intro j t ht
    have ht₀ : t = 0 := le_antisymm ht bot_le
    simpa only [ht₀, hω j, NNReal.coe_zero, h₀ j, sub_zero, abs_zero] using hr
  rw [measure_congr he, measure_univ]

end
end MindFormal.DeterministicBrownianShift.Joint
