/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Tools.A783TwiceDynkin.Moments
import BrownianMotion.StochasticIntegral.DoobLp
import MindFormal.Tools.ReflectedLocal
set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! **The even maximal moments of an original-source integral** (the Burkholder–Davis–Gundy upper
bound at even exponents; P3-14 §1 uses it for the flow estimate (6)). For a continuous adapted
version `N` of the integral of a row on `[0, T]`, and `p = 2m + 2`,

  `𝔼 (sup_{t ≤ T} |N_t|)^p ≤ c_m · 𝔼 (∫₀ᵀ e)^{p/2}`,

with `e` the row's energy density. For a bounded version this is Itô's formula for `N^p` (its
noise term has mean zero), the pointwise split `a^{2m} b ≤ δ a^{2m+2} + δ^{-m} b^{m+1}`, Doob's
`Lᵖ` inequality and absorption; in general the version is stopped where it leaves `[-K, K]`, whose
row is the original row cut at that stopping time, and `K` is let go. -/

namespace MindFormal.A1067NativeFlowKernel
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration A783TwiceDynkin
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

/-- The pointwise split behind the absorption. -/
theorem pow_mul_le_split {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) (m : ℕ) :
    a ^ (2 * m) * b ≤ δ * a ^ (2 * m + 2) + δ⁻¹ ^ m * b ^ (m + 1) := by
  rcases le_or_gt b (δ * a ^ 2) with h | h
  · have h1 : a ^ (2 * m) * b ≤ a ^ (2 * m) * (δ * a ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have h2 : a ^ (2 * m) * (δ * a ^ 2) = δ * a ^ (2 * m + 2) := by ring
    have h3 : 0 ≤ δ⁻¹ ^ m * b ^ (m + 1) := by positivity
    linarith
  · have ha2 : a ^ 2 ≤ b * δ⁻¹ := by
      rw [le_mul_inv_iff₀ hδ]; linarith [mul_comm δ (a ^ 2)]
    have h3 : a ^ (2 * m) ≤ (b * δ⁻¹) ^ m := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) ha2 m
    have h4 : a ^ (2 * m) * b ≤ (b * δ⁻¹) ^ m * b := mul_le_mul_of_nonneg_right h3 hb
    have h5 : (b * δ⁻¹) ^ m * b = δ⁻¹ ^ m * b ^ (m + 1) := by ring
    have h6 : 0 ≤ δ * a ^ (2 * m + 2) := by positivity
    linarith

/-- The constant of the even maximal bound at exponent `2m + 2`. -/
def bdgConst (m : ℕ) : ℝ :=
  (2 * (((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) - 1)) ^ (2 * m + 2) *
    (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) / 2)) ^ (m + 1)

theorem bdgConst_nonneg (m : ℕ) : 0 ≤ bdgConst m := by
  unfold bdgConst
  have : (0 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
  positivity

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {T : ℝ≥0}

/-- The energy of a row on `[0, T]`, path by path. -/
def rowEnergy (f : OriginalRow ℱ μ T J) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 T, rowEnergyDensity f (s, ω) ∂timeMeasure

theorem rowEnergy_nonneg (f : OriginalRow ℱ μ T J) (ω : Ω) : 0 ≤ rowEnergy f ω :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ rowEnergyDensity_nonneg f _

/-- The running maximum on `[0, T]`, as a real number. -/
def runMax (N : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ := (⨆ t ≤ T, ‖N t ω‖ₑ).toReal

theorem iSup_enorm_le_of_bound {N : ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : ∀ s ω, |N s ω| ≤ K) (ω : Ω) :
    (⨆ t ≤ T, ‖N t ω‖ₑ) ≤ ENNReal.ofReal K :=
  iSup₂_le fun t _ ↦ by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hK t ω)

theorem abs_le_runMax {N : ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : ∀ s ω, |N s ω| ≤ K) {t : ℝ≥0}
    (ht : t ≤ T) (ω : Ω) : |N t ω| ≤ runMax N T ω := by
  unfold runMax
  have hfin : (⨆ t ≤ T, ‖N t ω‖ₑ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_enorm_le_of_bound hK ω)
  rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ← Real.enorm_eq_ofReal_abs]
  exact le_iSup₂_of_le t ht le_rfl

theorem runMax_le {N : ℝ≥0 → Ω → ℝ} {K : ℝ} (hK : ∀ s ω, |N s ω| ≤ K) (ω : Ω) :
    runMax N T ω ≤ K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 ω)
  unfold runMax
  exact ENNReal.toReal_le_of_le_ofReal hK0 (iSup_enorm_le_of_bound hK ω)

theorem runMax_nonneg (N : ℝ≥0 → Ω → ℝ) (ω : Ω) : 0 ≤ runMax N T ω := ENNReal.toReal_nonneg

theorem measurable_iSup_enorm {N : ℝ≥0 → Ω → ℝ} (hNc : ∀ ω, Continuous fun s ↦ N s ω)
    (hNa : StronglyAdapted ℱ N) :
    Measurable fun ω ↦ ⨆ t ≤ T, ‖N t ω‖ₑ := by
  have heq : (fun ω ↦ ⨆ t ≤ T, ‖N t ω‖ₑ) = fun ω ↦ ⨆ t, ‖N (min t T) ω‖ₑ := by
    funext ω
    refine le_antisymm (iSup₂_le fun t ht ↦ le_iSup_of_le t (by rw [min_eq_left ht]))
      (iSup_le fun t ↦ le_iSup₂_of_le (min t T) (min_le_right _ _) le_rfl)
  rw [heq]
  have h := measurable_iSup_of_rightContinuous (f := fun t ω ↦ ‖N (min t T) ω‖ₑ)
    (fun ω ↦ (((hNc ω).comp (continuous_id.min continuous_const)).enorm).isRightContinuous)
    fun t ↦ ((hNa (min t T)).mono (ℱ.le _)).measurable.enorm
  convert h using 1
  funext ω
  simp only [iSup_apply]

/-- A continuous adapted version of the integral of a row is a martingale. -/
theorem martingale_of_version (f : OriginalRow ℱ μ T J) {N : ℝ≥0 → Ω → ℝ}
    (hNa : StronglyAdapted ℱ N) (hNv : ∀ᵐ ω ∂μ, ∀ s, N s ω = rowCont hB T f s ω) :
    Martingale N ℱ μ := by
  have hM := rowCont_martingale hB T f
  have hae : ∀ s, N s =ᵐ[μ] rowCont hB T f s := fun s ↦ by
    filter_upwards [hNv] with ω hω using hω s
  refine ⟨hNa, fun s t hst ↦ ?_⟩
  exact (condExp_congr_ae (hae t)).trans ((hM.2 s t hst).trans (hae s).symm)

/-- **The even maximal bound for a bounded version.** -/
theorem bdg_bounded (f : OriginalRow ℱ μ T J) {N : ℝ≥0 → Ω → ℝ}
    (hNc : ∀ ω, Continuous fun s ↦ N s ω) (hNa : StronglyAdapted ℱ N)
    (hNv : ∀ᵐ ω ∂μ, ∀ s, N s ω = rowCont hB T f s ω) {K : ℝ} (hK : ∀ s ω, |N s ω| ≤ K)
    (m : ℕ) :
    ∫⁻ ω, (⨆ t ≤ T, ‖N t ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ ≤
      ENNReal.ofReal (bdgConst m) * ∫⁻ ω, ENNReal.ofReal (rowEnergy f ω) ^ (m + 1) ∂μ := by
  set p : ℕ := 2 * m + 2 with hp
  -- the right side may be infinite
  by_cases hQ : ∫⁻ ω, ENNReal.ofReal (rowEnergy f ω) ^ (m + 1) ∂μ = ∞
  · rw [hQ]
    by_cases hc : bdgConst m = 0
    · -- the constant is positive
      exfalso
      unfold bdgConst at hc
      have h1 : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have : (0 : ℝ) < (2 * (((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) - 1)) ^ (2 * m + 2) *
          (((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) / 2)) ^ (m + 1) := by positivity
      linarith
    · rw [ENNReal.mul_top (by simpa using lt_of_le_of_ne (bdgConst_nonneg m) (Ne.symm hc))]
      exact le_top
  -- measurability
  have hNm : ∀ s, Measurable (N s) := fun s ↦ ((hNa s).mono (ℱ.le s)).measurable
  have hSm : Measurable (runMax N T) := (measurable_iSup_enorm hNc hNa).ennreal_toReal
  -- the energy is measurable
  have hQm : Measurable (rowEnergy f) := by
    have : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ≥0) ↦ rowEnergyDensity f (s, ω)) :=
      ((rowEnergyDensity_measurable f).mono ℱ.predictable_le_prod le_rfl).comp measurable_swap
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hQint : Integrable (fun ω ↦ rowEnergy f ω ^ (m + 1)) μ := by
    refine ⟨(hQm.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ pow_nonneg (rowEnergy_nonneg f ω) _)]
    simp_rw [ENNReal.ofReal_pow (rowEnergy_nonneg f _)]
    exact lt_top_iff_ne_top.mpr hQ
  -- Itô's formula for `N^p`
  let Y : ℝ≥0 → Ω → Unit → ℝ := fun s ω _ ↦ N (min s T) ω
  let F : (Unit → ℝ) → ℝ := fun y ↦ y () ^ p
  have hYc : ∀ ω, Continuous fun s ↦ Y s ω :=
    fun ω ↦ continuous_pi fun _ ↦ (hNc ω).comp (continuous_id.min continuous_const)
  have hYa : StronglyAdapted ℱ Y := by
    intro s
    have hm : StronglyMeasurable[ℱ s] (N (min s T)) :=
      (hNa (min s T)).mono (ℱ.mono (min_le_left _ _))
    exact (continuous_pi fun _ ↦ continuous_id).comp_stronglyMeasurable hm
  have hYp : IsStronglyPredictable ℱ Y :=
    hYa.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hYc ω).continuousWithinAt
  have hC : ∀ (i : Unit) s ω, |stateFirst F (Y s ω) i| ≤ p * K ^ (p - 1) := by
    intro i s ω
    cases i
    rw [unit_first, abs_mul, Nat.abs_cast, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hK _ _) _)
      (Nat.cast_nonneg _)
  have hYd : ∀ᵐ ω ∂μ, ∀ s (i : Unit), Y s ω i = (0 : Ω → Unit → ℝ) ω i +
      (fun (_ : Unit) (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) i s ω + rowCont hB T ((fun _ ↦ f) i) s ω := by
    filter_upwards [hNv] with ω h1 s i
    simp only [Pi.zero_apply, zero_add, Y]
    rw [h1, rowCont_min]
  have hI := finiteRowIto_boundedGradient hB (unit_contDiff p) T (fun _ ↦ f) 0
    (fun _ _ _ ↦ (0 : ℝ)) Y hYd measurable_const (fun _ _ ↦ measurable_const)
    (fun _ ↦ .of_forall fun _ ↦ continuousOn_const)
    (fun _ ↦ .of_forall fun _ ↦ boundedVariationOn_const_real 0 _) hYp
    (.of_forall hYc) hC
  set Cov := fun ω ↦ finiteCovarianceTerm F T (fun _ ↦ f) Y ω
  set Sto := finiteStochasticTerm hB T (unit_contDiff p) hYp hC (fun _ ↦ f)
  have hN0 : ∀ᵐ ω ∂μ, N 0 ω = 0 := by
    filter_upwards [hNv] with ω h using (h 0).trans (rowCont_zero hB T f ω)
  have hid : ∀ᵐ ω ∂μ, N T ω ^ p = Sto ω + (1 / 2 : ℝ) * Cov ω := by
    filter_upwards [hI, hN0] with ω hω h0
    have hz : (finiteStieltjes F (fun s ↦ Y s ω) (fun s i ↦ (fun _ _ _ ↦ (0 : ℝ)) i s ω) T) =
        0 := by
      unfold finiteStieltjes
      refine Finset.sum_eq_zero fun i _ ↦ localIntegral_zero_left T ?_
      exact ((stateFirst_continuous (unit_contDiff p) i).comp (hYc ω)).continuousOn
    have e0 : Y 0 ω () = 0 := by
      change N (min 0 T) ω = 0
      rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), h0]
    have eT : Y T ω () = N T ω := by simp only [Y, min_self]
    rw [hz] at hω
    rw [e0, eT, zero_pow (by omega : p ≠ 0), sub_zero, zero_add] at hω
    exact hω
  have hSto : Integrable Sto μ := finiteStochasticTerm_integrable hB T _ _ _ _
  have hSto0 : ∫ ω, Sto ω ∂μ = 0 := finiteStochasticTerm_integral_zero hB T _ _ _ _
  have hNT : Integrable (fun ω ↦ N T ω ^ p) μ := by
    refine Integrable.of_bound (C := K ^ p) ((hNm T).pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK T ω) p
  have hCovI : Integrable Cov μ := by
    refine ((hNT.sub hSto).const_mul 2).congr ?_
    filter_upwards [hid] with ω hω
    simp only [Pi.sub_apply]
    rw [hω]
    ring
  -- the covariance term, path by path
  have hev : Even (p - 2) := ⟨m, by omega⟩
  have hCovb : ∀ᵐ ω ∂μ,
      Cov ω ≤ (p * (p - 1 : ℕ) : ℝ) * (runMax N T ω ^ (2 * m) * rowEnergy f ω) := by
    filter_upwards [ae_integrableOn_section (rowCovDensity_integrable f f)] with ω hint
    have hcov : Cov ω = ∫ s in Ioc 0 T, (p * (p - 1 : ℕ) : ℝ) * N (min s T) ω ^ (p - 2) *
        rowCovDensity f f (s, ω) ∂timeMeasure := by
      simp only [Cov, finiteCovarianceTerm, Finset.univ_unique, Finset.sum_singleton]
      congr 1
      funext s
      rw [show (default : Unit) = () from rfl, unit_second]
    have hed : ∀ s, rowCovDensity f f (s, ω) = rowEnergyDensity f (s, ω) := fun s ↦ by
      rw [rowEnergyDensity_eq]; simp only [rowCovDensity, sq]
    have hpt : ∀ s, (p * (p - 1 : ℕ) : ℝ) * N (min s T) ω ^ (p - 2) * rowCovDensity f f (s, ω) ≤
        (p * (p - 1 : ℕ) : ℝ) * runMax N T ω ^ (2 * m) * rowEnergyDensity f (s, ω) := by
      intro s
      rw [hed s, show p - 2 = 2 * m by omega]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (rowEnergyDensity_nonneg f _)
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le_runMax hK (min_le_right s T) ω) 2) m
    have hint' : IntegrableOn (fun s ↦ rowEnergyDensity f (s, ω)) (Ioc 0 T) timeMeasure :=
      hint.congr_fun (fun s _ ↦ hed s) measurableSet_Ioc
    have hLHS : IntegrableOn (fun s ↦ (p * (p - 1 : ℕ) : ℝ) * N (min s T) ω ^ (p - 2) *
        rowCovDensity f f (s, ω)) (Ioc 0 T) timeMeasure := by
      refine hint.bdd_mul (c := (p * (p - 1 : ℕ) : ℝ) * K ^ (p - 2)) ?_
        (Eventually.of_forall fun s ↦ ?_)
      · exact (continuous_const.mul (((hNc ω).comp
          (continuous_id.min continuous_const)).pow _)).measurable.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_pow,
          show |((p : ℝ) * ((p - 1 : ℕ) : ℝ))| = (p : ℝ) * ((p - 1 : ℕ) : ℝ) from
            abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hK _ _) _)
          (by positivity)
    rw [hcov]
    refine (setIntegral_mono_on hLHS (hint'.const_mul _) measurableSet_Ioc
      fun s _ ↦ hpt s).trans (le_of_eq ?_)
    rw [integral_const_mul, rowEnergy]
    ring
  -- the terminal moment
  have hmain : ∫ ω, N T ω ^ p ∂μ = (1 / 2 : ℝ) * ∫ ω, Cov ω ∂μ := by
    rw [integral_congr_ae hid, integral_add hSto (hCovI.const_mul _), hSto0,
      integral_const_mul, zero_add]
  have hSint : ∀ j : ℕ, Integrable (fun ω ↦ runMax N T ω ^ j) μ := fun j ↦
    Integrable.of_bound (C := K ^ j) (hSm.pow_const j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (runMax_nonneg N ω)]
        exact pow_le_pow_left₀ (runMax_nonneg N ω) (runMax_le hK ω) j)
  -- Doob's inequality in real form
  set D : ℝ := (((p : ℕ) : ℝ) / ((p : ℕ) - 1)) ^ p with hD
  have hp1 : (1 : ℝ) < (p : ℝ) := by rw [hp]; push_cast; linarith
  have hD0 : 0 ≤ D := by
    rw [hD]; exact pow_nonneg (div_nonneg (by positivity) (by linarith)) _
  have hDoobE := integral_iSup_le_norm_rpow_le (martingale_of_version f hNa hNv) T
    (fun ω ↦ (hNc ω).isRightContinuous) hp1
  have hfin : ∀ ω, (⨆ t ≤ T, ‖N t ω‖ₑ) ≠ ∞ := fun ω ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_enorm_le_of_bound hK ω)
  have hlhs : ∫⁻ ω, (⨆ t ≤ T, ‖N t ω‖ₑ) ^ ((p : ℕ) : ℝ) ∂μ =
      ENNReal.ofReal (∫ ω, runMax N T ω ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hSint p)
      (.of_forall fun ω ↦ pow_nonneg (runMax_nonneg N ω) _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (runMax_nonneg N ω), runMax,
      ENNReal.ofReal_toReal (hfin ω)]
  have hrhs : ∫⁻ ω, ‖N T ω‖ₑ ^ ((p : ℕ) : ℝ) ∂μ = ENNReal.ofReal (∫ ω, N T ω ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hNT
      (.of_forall fun ω ↦ (show Even p from ⟨m + 1, by omega⟩).pow_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      (show Even p from ⟨m + 1, by omega⟩).pow_abs]
  have hD0' : 0 ≤ (((p : ℕ) : ℝ) / ((p : ℕ) - 1)) ^ ((p : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact hD0
  rw [hlhs, hrhs, ← ENNReal.ofReal_mul hD0', Real.rpow_natCast] at hDoobE
  have hDoob : ∫ ω, runMax N T ω ^ p ∂μ ≤ D * ∫ ω, N T ω ^ p ∂μ := by
    have h := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hD0 ?_)).mp hDoobE
    · simpa [hD] using h
    · exact integral_nonneg fun ω ↦ (show Even p from ⟨m + 1, by omega⟩).pow_nonneg (N T ω)
  -- absorption
  set c : ℝ := (p : ℝ) * ((p - 1 : ℕ) : ℝ) / 2 with hc
  have hc0 : 0 < c := by
    rw [hc]; have : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
      have : 1 ≤ p - 1 := by omega
      exact_mod_cast this
    positivity
  have hD1 : 0 < D := by
    rw [hD]; exact pow_pos (div_pos (by positivity) (by linarith)) _
  set δ : ℝ := (2 * D * c)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hsplit : ∀ ω, runMax N T ω ^ (2 * m) * rowEnergy f ω ≤
      δ * runMax N T ω ^ (2 * m + 2) + δ⁻¹ ^ m * rowEnergy f ω ^ (m + 1) := fun ω ↦
    pow_mul_le_split (runMax_nonneg N ω) (rowEnergy_nonneg f ω) hδ0 m
  have hM : ∫ ω, N T ω ^ p ∂μ ≤ c * (δ * ∫ ω, runMax N T ω ^ p ∂μ +
      δ⁻¹ ^ m * ∫ ω, rowEnergy f ω ^ (m + 1) ∂μ) := by
    rw [hmain]
    have h1 : ∫ ω, Cov ω ∂μ ≤ ∫ ω, (p * (p - 1 : ℕ) : ℝ) *
        (δ * runMax N T ω ^ p + δ⁻¹ ^ m * rowEnergy f ω ^ (m + 1)) ∂μ := by
      refine integral_mono_ae hCovI ?_ ?_
      · exact (((hSint p).const_mul δ).add (hQint.const_mul _)).const_mul _
      · filter_upwards [hCovb] with ω hω
        exact hω.trans (mul_le_mul_of_nonneg_left (by rw [hp]; exact hsplit ω) (by positivity))
    rw [integral_const_mul, integral_add ((hSint p).const_mul δ) (hQint.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    rw [hc]
    nlinarith
  have hA : ∫ ω, runMax N T ω ^ p ∂μ ≤
      2 * D * c * δ⁻¹ ^ m * ∫ ω, rowEnergy f ω ^ (m + 1) ∂μ := by
    have hDc : D * c * δ = 1 / 2 := by rw [hδ]; field_simp
    set A := ∫ ω, runMax N T ω ^ p ∂μ
    set X := δ⁻¹ ^ m * ∫ ω, rowEnergy f ω ^ (m + 1) ∂μ
    have h := hDoob.trans (mul_le_mul_of_nonneg_left hM hD0)
    have he : D * (c * (δ * A + X)) = (D * c * δ) * A + D * c * X := by ring
    rw [he, hDc] at h
    have he2 : 2 * D * c * δ⁻¹ ^ m * ∫ ω, rowEnergy f ω ^ (m + 1) ∂μ = 2 * (D * c * X) := by
      simp only [X]; ring
    rw [he2]
    linarith
  have hfinal : 2 * D * c * δ⁻¹ ^ m = bdgConst m := by
    rw [hδ, inv_inv, bdgConst, hD, hc, ← pow_succ']
    have h1 : p - 1 = 2 * m + 1 := by omega
    rw [h1]
  rw [hfinal] at hA
  rw [hlhs]
  calc ENNReal.ofReal (∫ ω, runMax N T ω ^ p ∂μ)
      ≤ ENNReal.ofReal (bdgConst m * ∫ ω, rowEnergy f ω ^ (m + 1) ∂μ) :=
        ENNReal.ofReal_le_ofReal hA
    _ = ENNReal.ofReal (bdgConst m) * ∫⁻ ω, ENNReal.ofReal (rowEnergy f ω) ^ (m + 1) ∂μ := by
      rw [ENNReal.ofReal_mul (bdgConst_nonneg m), ofReal_integral_eq_lintegral_ofReal hQint
        (.of_forall fun ω ↦ pow_nonneg (rowEnergy_nonneg f ω) _)]
      congr 1
      exact lintegral_congr fun ω ↦ ENNReal.ofReal_pow (rowEnergy_nonneg f ω) _

/-- The exit time of a scalar process from `(-K, K)`, capped at `T`, as a real time. -/
def capExit (N : ℝ≥0 → Ω → ℝ) (K T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if h : exitTime (fun s ω (_ : Unit) ↦ N s ω) K ω ≤ T then
    (exitTime (fun s ω (_ : Unit) ↦ N s ω) K ω).untop (ne_top_of_le_ne_top WithTop.coe_ne_top h)
  else T

theorem coe_capExit (N : ℝ≥0 → Ω → ℝ) (K T : ℝ≥0) (ω : Ω) :
    (capExit N K T ω : WithTop ℝ≥0) = min (exitTime (fun s ω (_ : Unit) ↦ N s ω) K ω) T := by
  unfold capExit
  split_ifs with h
  · rw [WithTop.coe_untop, min_eq_left h]
  · rw [min_eq_right (le_of_lt (not_le.mp h))]

theorem capExit_le (N : ℝ≥0 → Ω → ℝ) (K T : ℝ≥0) (ω : Ω) : capExit N K T ω ≤ T := by
  have h := coe_capExit N K T ω
  have : (capExit N K T ω : WithTop ℝ≥0) ≤ T := h ▸ min_le_right _ _
  exact_mod_cast this

theorem isStoppingTime_capExit {N : ℝ≥0 → Ω → ℝ} (hNc : ∀ ω, Continuous fun s ↦ N s ω)
    (hNa : StronglyAdapted ℱ N) (K T : ℝ≥0) :
    IsStoppingTime ℱ (fun ω ↦ (capExit N K T ω : WithTop ℝ≥0)) := by
  have hZa : StronglyAdapted ℱ (fun s ω (_ : Unit) ↦ N s ω) := fun s ↦
    (continuous_pi fun _ ↦ continuous_id).comp_stronglyMeasurable (hNa s)
  have hZc : ∀ ω, Continuous fun s ↦ (fun (_ : Unit) ↦ N s ω) :=
    fun ω ↦ continuous_pi fun _ ↦ hNc ω
  have h := (isStoppingTime_exitTime hZa hZc K).min_const T
  convert h using 1
  funext ω
  exact coe_capExit N K T ω

/-- Up to the capped exit time, a process starting at zero stays in `[-K, K]`. -/
theorem abs_le_of_capExit {N : ℝ≥0 → Ω → ℝ} (hNc : ∀ ω, Continuous fun s ↦ N s ω)
    (hN0 : ∀ ω, N 0 ω = 0) (K T : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    |N (min s (capExit N K T ω)) ω| ≤ K := by
  have hZc : Continuous fun t ↦ (fun (_ : Unit) ↦ N t ω) := continuous_pi fun _ ↦ hNc ω
  have hn : ∀ t, ‖(fun (_ : Unit) ↦ N t ω)‖ = |N t ω| := fun t ↦ by
    rw [pi_norm_const, Real.norm_eq_abs]
  set r := min s (capExit N K T ω)
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with h0 | hpos
  · rw [← h0, hN0]; simp
  · have hle : (r : WithTop ℝ≥0) ≤ exitTime (fun s ω (_ : Unit) ↦ N s ω) K ω := by
      have : (r : WithTop ℝ≥0) ≤ capExit N K T ω := by exact_mod_cast min_le_right _ _
      exact this.trans (by rw [coe_capExit]; exact min_le_left _ _)
    have := norm_le_of_le_exitTime (Z := fun s ω (_ : Unit) ↦ N s ω) hZc hpos hle
    rwa [hn] at this

/-- **The even maximal bound** (Burkholder–Davis–Gundy at `p = 2m + 2`): for a continuous adapted
version of the integral of a row, starting at zero,
`𝔼 (sup_{t ≤ T} |N_t|)^p ≤ c_m 𝔼 (∫₀ᵀ e)^{p/2}`. -/
theorem bdg_even (f : OriginalRow ℱ μ T J) {N : ℝ≥0 → Ω → ℝ}
    (hNc : ∀ ω, Continuous fun s ↦ N s ω) (hNa : StronglyAdapted ℱ N) (hN0 : ∀ ω, N 0 ω = 0)
    (hNv : ∀ᵐ ω ∂μ, ∀ s, N s ω = rowCont hB T f s ω) (m : ℕ) :
    ∫⁻ ω, (⨆ t ≤ T, ‖N t ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ ≤
      ENNReal.ofReal (bdgConst m) * ∫⁻ ω, ENNReal.ofReal (rowEnergy f ω) ^ (m + 1) ∂μ := by
  -- the stopped versions
  let σ : ℕ → Ω → ℝ≥0 := fun K ↦ capExit N K T
  have hσ : ∀ K, IsStoppingTime ℱ (fun ω ↦ (σ K ω : WithTop ℝ≥0)) := fun K ↦
    isStoppingTime_capExit hNc hNa K T
  let NK : ℕ → ℝ≥0 → Ω → ℝ := fun K s ω ↦ N (min s (σ K ω)) ω
  let fK : ℕ → OriginalRow ℱ μ T J := fun K ↦
    restrictRow T (stopSet fun ω ↦ (σ K ω : WithTop ℝ≥0)) (measurableSet_stopSet (hσ K)) f
  have hNKc : ∀ K ω, Continuous fun s ↦ NK K s ω := fun K ω ↦
    (hNc ω).comp (continuous_id.min continuous_const)
  have hNKa : ∀ K, StronglyAdapted ℱ (NK K) := fun K ↦ by
    have h := hNa.stoppedProcess hNc (hσ K)
    intro s
    convert h s using 1
    funext ω
    rw [stopped_apply]
  have hNKv : ∀ K, ∀ᵐ ω ∂μ, ∀ s, NK K s ω = rowCont hB T (fK K) s ω := fun K ↦ by
    filter_upwards [rowCont_stopSet hB T f (hσ K), hNv] with ω h1 h2 s
    rw [h1 s, stopped_apply]
    exact h2 _
  have hNKb : ∀ K s ω, |NK K s ω| ≤ K := fun K s ω ↦ abs_le_of_capExit hNc hN0 K T s ω
  -- the energy of a cut row is at most the energy of the row
  have hE : ∀ K, ∀ᵐ ω ∂μ, rowEnergy (fK K) ω ≤ rowEnergy f ω := fun K ↦ by
    filter_upwards [restricted_cov (σ K) (hσ K) f f,
      ae_integrableOn_section (rowCovDensity_integrable f f)] with ω hR hint
    have hed : ∀ (g : OriginalRow ℱ μ T J) s, rowCovDensity g g (s, ω) =
        rowEnergyDensity g (s, ω) := fun g s ↦ by
      rw [rowEnergyDensity_eq]; simp only [rowCovDensity, sq]
    have hint' : IntegrableOn (fun s ↦ rowEnergyDensity f (s, ω)) (Ioc 0 T) timeMeasure :=
      hint.congr_fun (fun s _ ↦ hed f s) measurableSet_Ioc
    have h1 : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), rowEnergyDensity (fK K) (s, ω) =
        (Iic (σ K ω)).indicator (fun s ↦ rowEnergyDensity f (s, ω)) s := by
      filter_upwards [hR] with s hs
      rw [← hed (fK K)]
      change rowCovDensity (restrictRow T _ _ f) (restrictRow T _ _ f) (s, ω) = _
      rw [hs]
      by_cases h : s ≤ σ K ω
      · rw [if_pos h, indicator_of_mem (show s ∈ Iic (σ K ω) from h), hed f]
      · rw [if_neg h, indicator_of_notMem (show s ∉ Iic (σ K ω) from h)]
    unfold rowEnergy
    rw [integral_congr_ae h1]
    refine setIntegral_mono_on (hint'.indicator measurableSet_Iic) hint' measurableSet_Ioc
      fun s _ ↦ ?_
    by_cases h : s ∈ Iic (σ K ω)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; exact rowEnergyDensity_nonneg f _
  have hbound : ∀ K : ℕ, ∫⁻ ω, (⨆ t ≤ T, ‖NK K t ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ ≤
      ENNReal.ofReal (bdgConst m) * ∫⁻ ω, ENNReal.ofReal (rowEnergy f ω) ^ (m + 1) ∂μ := by
    intro K
    refine (bdg_bounded (fK K) (hNKc K) (hNKa K) (hNKv K) (hNKb K) m).trans ?_
    refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
    filter_upwards [hE K] with ω hω
    exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hω) _
  -- let the level go
  have hlim : ∀ ω, ∀ᶠ K in atTop, (⨆ t ≤ T, ‖NK K t ω‖ₑ) = ⨆ t ≤ T, ‖N t ω‖ₑ := by
    intro ω
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hNc ω).continuousOn
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt C
    filter_upwards [eventually_ge_atTop K₀] with K hK
    have hσT : σ K ω = T := by
      change capExit N K T ω = T
      unfold capExit
      rw [dif_neg]
      intro hle
      have hZc : Continuous fun t ↦ (fun (_ : Unit) ↦ N t ω) := continuous_pi fun _ ↦ hNc ω
      obtain ⟨s, hs, hKs⟩ := (exitTime_le_iff (Z := fun s ω (_ : Unit) ↦ N s ω) hZc T).mp hle
      have h1 := hC s ⟨bot_le, hs⟩
      rw [pi_norm_const] at hKs
      have : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
      push_cast at hKs
      linarith
    refine le_antisymm (iSup₂_le fun t ht ↦ ?_) (iSup₂_le fun t ht ↦ ?_)
    · refine le_iSup₂_of_le t ht ?_
      simp only [NK, hσT, min_eq_left ht, le_refl]
    · refine le_iSup₂_of_le t ht ?_
      simp only [NK, hσT, min_eq_left ht, le_refl]
  have hmeas : ∀ K, Measurable fun ω ↦ (⨆ t ≤ T, ‖NK K t ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) :=
    fun K ↦ (measurable_iSup_enorm (hNKc K) (hNKa K)).pow_const _
  calc ∫⁻ ω, (⨆ t ≤ T, ‖N t ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ
      = ∫⁻ ω, liminf (fun K ↦ (⨆ t ≤ T, ‖NK K t ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ)) atTop ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        refine (Tendsto.liminf_eq ?_).symm
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hlim ω] with K hK
        rw [hK]
    _ ≤ liminf (fun K ↦ ∫⁻ ω, (⨆ t ≤ T, ‖NK K t ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨K, hK⟩ := hb.exists
        exact hK.trans (hbound K)

/-- **The even maximal bound at an intermediate time**: up to `t ≤ T`, with the energy on
`(0, t]`. -/
theorem bdg_even_at (f : OriginalRow ℱ μ T J) {N : ℝ≥0 → Ω → ℝ}
    (hNc : ∀ ω, Continuous fun s ↦ N s ω) (hNa : StronglyAdapted ℱ N) (hN0 : ∀ ω, N 0 ω = 0)
    (hNv : ∀ᵐ ω ∂μ, ∀ s, N s ω = rowCont hB T f s ω) (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, (⨆ r ≤ t, ‖N r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ ≤
      ENNReal.ofReal (bdgConst m) * ∫⁻ ω, ENNReal.ofReal
        (∫ s in Ioc 0 t, rowEnergyDensity f (s, ω) ∂timeMeasure) ^ (m + 1) ∂μ := by
  have hcs := const_stopping (ℱ := ℱ) t
  let ft := restrictRow T (stopSet fun _ : Ω ↦ (t : WithTop ℝ≥0)) (measurableSet_stopSet hcs) f
  let Nt : ℝ≥0 → Ω → ℝ := fun s ω ↦ N (min s t) ω
  have hNtc : ∀ ω, Continuous fun s ↦ Nt s ω := fun ω ↦
    (hNc ω).comp (continuous_id.min continuous_const)
  have hNta : StronglyAdapted ℱ Nt := fun s ↦ (hNa (min s t)).mono (ℱ.mono (min_le_left _ _))
  have hNt0 : ∀ ω, Nt 0 ω = 0 := fun ω ↦ by
    simp only [Nt, min_eq_left (zero_le : (0 : ℝ≥0) ≤ t), hN0]
  have hNtv : ∀ᵐ ω ∂μ, ∀ s, Nt s ω = rowCont hB T ft s ω := by
    filter_upwards [rowCont_stopSet hB T f hcs, hNv] with ω h1 h2 s
    rw [h1 s]
    simp only [Nt, stoppedProcess, ← WithTop.coe_min]
    exact h2 _
  have h := bdg_even ft hNtc hNta hNt0 hNtv m
  have hsup : ∀ ω, (⨆ r ≤ T, ‖Nt r ω‖ₑ) = ⨆ r ≤ t, ‖N r ω‖ₑ := fun ω ↦ by
    refine le_antisymm (iSup₂_le fun r hr ↦ le_iSup₂_of_le (min r t) (min_le_right _ _) le_rfl)
      (iSup₂_le fun r hr ↦ le_iSup₂_of_le r (hr.trans ht) ?_)
    simp only [Nt, min_eq_left hr, le_refl]
  simp_rw [hsup] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [restricted_cov (fun _ ↦ t) hcs f f,
    ae_integrableOn_section (rowCovDensity_integrable f f)] with ω hR hint
  have hed : ∀ (g : OriginalRow ℱ μ T J) s, rowCovDensity g g (s, ω) =
      rowEnergyDensity g (s, ω) := fun g s ↦ by
    rw [rowEnergyDensity_eq]; simp only [rowCovDensity, sq]
  congr 2
  unfold rowEnergy
  have h1 : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), rowEnergyDensity ft (s, ω) =
      (Iic t).indicator (fun s ↦ rowEnergyDensity f (s, ω)) s := by
    filter_upwards [hR] with s hs
    rw [← hed ft]
    change rowCovDensity (restrictRow T _ _ f) (restrictRow T _ _ f) (s, ω) = _
    rw [hs]
    by_cases h : s ≤ t
    · rw [if_pos h, indicator_of_mem (show s ∈ Iic t from h), hed f]
    · rw [if_neg h, indicator_of_notMem (show s ∉ Iic t from h)]
  rw [integral_congr_ae h1, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    min_eq_right ht]

/-- A process with almost surely continuous paths, adapted to a filtration knowing every null set
at time `0`, has a modification with every path continuous, still adapted, agreeing with it at all
times off one null set and starting where it starts. -/
theorem exists_continuous_modification (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {E : Type*} [TopologicalSpace E] [Zero E] {N : ℝ≥0 → Ω → E}
    (hNc : ∀ᵐ ω ∂μ, Continuous fun s ↦ N s ω) (hNa : StronglyAdapted ℱ N) :
    ∃ N' : ℝ≥0 → Ω → E, (∀ ω, Continuous fun s ↦ N' s ω) ∧ StronglyAdapted ℱ N' ∧
      (∀ᵐ ω ∂μ, ∀ s, N' s ω = N s ω) ∧ ∀ s ω, N s ω = 0 → N' s ω = 0 := by
  classical
  obtain ⟨S, hSsub, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.mp hNc)
  have hS : MeasurableSet[ℱ 0] S := hnull S hS0
  refine ⟨fun s ω ↦ if ω ∈ S then 0 else N s ω, fun ω ↦ ?_, fun s ↦ ?_, ?_, fun s ω h ↦ ?_⟩
  · by_cases hω : ω ∈ S
    · simp only [hω, if_true]; exact continuous_const
    · simp only [hω, if_false]
      by_contra hc
      exact hω (hSsub hc)
  · exact StronglyMeasurable.ite (ℱ.mono zero_le S hS) stronglyMeasurable_const (hNa s)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS0] with ω hω s
    simp [hω]
  · by_cases hω : ω ∈ S <;> simp [hω, h]

/-- **The even maximal bound for an almost surely continuous version**, on a filtration knowing
every null set at time `0`, at every intermediate time. -/
theorem bdg_even_ae (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    (f : OriginalRow ℱ μ T J) {N : ℝ≥0 → Ω → ℝ}
    (hNc : ∀ᵐ ω ∂μ, Continuous fun s ↦ N s ω) (hNa : StronglyAdapted ℱ N) (hN0 : ∀ ω, N 0 ω = 0)
    (hNv : ∀ᵐ ω ∂μ, ∀ s, N s ω = rowCont hB T f s ω) (m : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, (⨆ r ≤ t, ‖N r ω‖ₑ) ^ ((2 * m + 2 : ℕ) : ℝ) ∂μ ≤
      ENNReal.ofReal (bdgConst m) * ∫⁻ ω, ENNReal.ofReal
        (∫ s in Ioc 0 t, rowEnergyDensity f (s, ω) ∂timeMeasure) ^ (m + 1) ∂μ := by
  obtain ⟨N', hc, ha, hae, hz⟩ := exists_continuous_modification hnull hNc hNa
  have h := bdg_even_at f hc ha (fun ω ↦ hz 0 ω (hN0 ω))
    (by filter_upwards [hae, hNv] with ω h1 h2 s; rw [h1, h2]) m ht
  refine le_of_eq_of_le (lintegral_congr_ae ?_) h
  filter_upwards [hae] with ω hω
  simp_rw [hω]

end
end MindFormal.A1067NativeFlowKernel
