import MindFormal.Tools.BrownianMaximal
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance
set_option linter.style.header false

/-!
A constant loading of independent Brownian sources, one coordinate at a time. When the sources'
whole paths are independent, a row Σⱼ aⱼ Bʲ of a constant loading divided by its Euclidean norm
is a standard Brownian motion; its excursion over a horizon therefore has a single source's
exponential bound with variance the row's squared norm, 2·exp(−b²/(2‖a‖²H)). Summed over the
coordinates of a loading matrix this is the per-coordinate bound of a correlated sum, the
certificate (C8)/(OC4)/(SI2) charges; no stochastic integral enters.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}

/-- A row of a constant loading: Σⱼ aⱼ Bʲ_t at the sample z. -/
def loadedSum (a : J → ℝ) (B : J → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (z : Ω) : ℝ :=
  ∑ j, a j * B j t z

/-- The squared Euclidean norm of a loading row. -/
def loadNormSq (a : J → ℝ) : ℝ := ∑ j, a j ^ 2

theorem loadNormSq_nonneg (a : J → ℝ) : 0 ≤ loadNormSq a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A loading row with zero squared norm is zero. -/
theorem eq_zero_of_loadNormSq_eq_zero {a : J → ℝ} (h : loadNormSq a = 0) (j : J) : a j = 0 := by
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (a i))).mp h j
    (Finset.mem_univ j)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'

/-- Any multiple of a row of independent Brownian sources is a Gaussian process: its values at
finitely many times are a linear image of the sources' values there, which are jointly Gaussian
because the sources are independent and each is Gaussian. -/
theorem loaded_isGaussianProcess {B : J → ℝ≥0 → Ω → ℝ} (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j z ↦ fun t ↦ B j t z) μ) (a : J → ℝ) (c : ℝ) :
    IsGaussianProcess (fun t z ↦ c * loadedSum a B t z) μ := by
  constructor
  intro I
  have hX1 : ∀ j, HasGaussianLaw (fun z ↦ I.restrict (B j · z)) μ :=
    fun j ↦ (hB j).isGaussianProcess.hasGaussianLaw I
  have hX2 : iIndepFun (fun j z ↦ I.restrict (B j · z)) μ :=
    hind.comp (fun _ (f : ℝ≥0 → ℝ) ↦ I.restrict f) (fun _ ↦ Finset.measurable_restrict _)
  have hV := iIndepFun.hasGaussianLaw hX1 hX2
  let L : (J → (I → ℝ)) →L[ℝ] (I → ℝ) := c • ∑ j, a j • ContinuousLinearMap.proj j
  have hL := hV.map L
  convert hL using 1
  funext z
  funext i
  simp [L, loadedSum, Finset.mul_sum, Finset.restrict]

/-- The time-t value of a Brownian source is square integrable. -/
theorem brownian_memLp_two {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ) (t : ℝ≥0) :
    MemLp (B t) 2 μ :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- The covariance of two values of a loaded row: for s ≤ t, Cov(Σaⱼ Bʲ_s, Σaⱼ Bʲ_t) = ‖a‖²s,
the cross terms of different sources vanishing by independence. -/
theorem loaded_covariance [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j z ↦ fun t ↦ B j t z) μ) (a : J → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    cov[loadedSum a B s, loadedSum a B t; μ] = loadNormSq a * s := by
  classical
  have hmem (u : ℝ≥0) (j : J) : MemLp (fun z ↦ a j * B j u z) 2 μ :=
    (brownian_memLp_two (hB j) u).const_mul (a j)
  have hcov : cov[loadedSum a B s, loadedSum a B t; μ] =
      ∑ j, ∑ k, cov[fun z ↦ a j * B j s z, fun z ↦ a k * B k t z; μ] :=
    covariance_fun_sum_fun_sum (hmem s) (hmem t)
  rw [hcov]
  have hterm (j k : J) : cov[fun z ↦ a j * B j s z, fun z ↦ a k * B k t z; μ] =
      if j = k then a j ^ 2 * s else 0 := by
    rw [covariance_const_mul_left, covariance_const_mul_right]
    split_ifs with hjk
    · subst hjk
      rw [(hB j).covariance_fun_eval s t, min_eq_left hst]
      ring
    · have hi : IndepFun (fun z ↦ fun u ↦ B j u z) (fun z ↦ fun u ↦ B k u z) μ :=
        hind.indepFun hjk
      have hi' : IndepFun (B j s) (B k t) μ :=
        hi.comp (measurable_pi_apply s) (measurable_pi_apply t)
      rw [hi'.covariance_eq_zero (brownian_memLp_two (hB j) s) (brownian_memLp_two (hB k) t)]
      ring
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [loadNormSq, Finset.sum_mul]

/-- A row of a constant loading of independent Brownian sources, divided by its Euclidean norm,
is a standard Brownian motion. -/
theorem loaded_isBrownianReal [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}
    (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j z ↦ fun t ↦ B j t z) μ) (a : J → ℝ) (ha : 0 < loadNormSq a) :
    IsBrownianReal (fun t z ↦ (Real.sqrt (loadNormSq a))⁻¹ * loadedSum a B t z) μ := by
  set c := (Real.sqrt (loadNormSq a))⁻¹ with hc
  have hc2 : c ^ 2 * loadNormSq a = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  refine ⟨IsGaussianProcess.isPreBrownianReal_of_covariance
    (loaded_isGaussianProcess hB hind a c) (fun t ↦ ?_) (fun s t hst ↦ ?_), ?_⟩
  · simp only [loadedSum, Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ ↦ ((brownian_memLp_two (hB j) t).integrable
      one_le_two).const_mul _ |>.const_mul _]
    simp [integral_const_mul, (hB _).integral_eval]
  · have h := loaded_covariance hB hind a hst
    change cov[fun z ↦ c * loadedSum a B s z, fun z ↦ c * loadedSum a B t z; μ] = s
    rw [covariance_const_mul_left, covariance_const_mul_right]
    rw [h, ← mul_assoc, ← mul_assoc, ← sq, hc2, one_mul]
  · have hall : ∀ᵐ z ∂μ, ∀ j, Continuous (fun t ↦ B j t z) :=
      ae_all_iff.mpr fun j ↦ (hB j).cont
    filter_upwards [hall] with z hz
    exact (continuous_finsetSum _ fun j _ ↦ (hz j).const_mul _).const_mul _

/-- The per-coordinate excursion bound of a constant loading: for independent Brownian sources, a
row a, a positive horizon H and a positive level b, the chance that |Σⱼ aⱼ Bʲ| reaches b by H is
at most 2·exp(−b²/(2‖a‖²H)) (no chance at all for a zero row). -/
theorem loaded_excursion {B : J → ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure μ]
    (hB : ∀ j, IsBrownianReal (B j) μ) (hind : iIndepFun (fun j z ↦ fun t ↦ B j t z) μ)
    (a : J → ℝ) (H : ℝ≥0) (hH : 0 < H) {b : ℝ} (hb : 0 < b) :
    μ.real {z | ∃ t ≤ H, b ≤ |loadedSum a B t z|} ≤
      if loadNormSq a = 0 then 0 else 2 * Real.exp (-(b ^ 2 / (2 * loadNormSq a * H))) := by
  split_ifs with h0
  · have hempty : {z | ∃ t ≤ H, b ≤ |loadedSum a B t z|} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le]
      intro t _
      simp [loadedSum, eq_zero_of_loadNormSq_eq_zero h0, hb]
    rw [hempty, measureReal_empty]
  · have ha : 0 < loadNormSq a := lt_of_le_of_ne (loadNormSq_nonneg a) (Ne.symm h0)
    set r := Real.sqrt (loadNormSq a) with hr
    have hrpos : 0 < r := Real.sqrt_pos.mpr ha
    have hbound := brownian_continuous_absolute (loaded_isBrownianReal hB hind a ha) H hH (b / r)
      (div_pos hb hrpos)
    have hset : {z | ∃ t ≤ H, b ≤ |loadedSum a B t z|} =
        {z | ∃ t ≤ H, b / r ≤ |r⁻¹ * loadedSum a B t z|} := by
      ext z
      simp only [Set.mem_ofPred_eq, abs_mul, abs_inv, abs_of_pos hrpos]
      constructor
      · rintro ⟨t, ht, h⟩
        refine ⟨t, ht, ?_⟩
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hrpos.le)
      · rintro ⟨t, ht, h⟩
        refine ⟨t, ht, ?_⟩
        rw [div_eq_inv_mul] at h
        exact le_of_mul_le_mul_left h (inv_pos.mpr hrpos)
    rw [hset]
    refine hbound.trans (le_of_eq ?_)
    congr 2
    rw [div_pow, hr, Real.sq_sqrt ha.le]
    field_simp

/-- The certificate over every coordinate of a constant loading matrix: for independent Brownian
sources, a horizon H > 0, positive levels b_d and bounds G_d ≥ ‖M_d‖ on the rows' Euclidean
norms, the chance that some coordinate's loaded sum reaches its level by H is at most
Σ over the rows that are not zero of 2·exp(−b_d²/(2G_d²H)). Correlations between rows are
allowed: the union bound needs no independence between coordinates. -/
theorem loaded_excursion_union {D : Type*} [Fintype D] {B : J → ℝ≥0 → Ω → ℝ}
    [IsProbabilityMeasure μ] (hB : ∀ j, IsBrownianReal (B j) μ)
    (hind : iIndepFun (fun j z ↦ fun t ↦ B j t z) μ) (M : D → J → ℝ) (H : ℝ≥0) (hH : 0 < H)
    (b G : D → ℝ) (hb : ∀ d, 0 < b d) (hG : ∀ d, Real.sqrt (loadNormSq (M d)) ≤ G d) :
    μ.real {z | ∃ d, ∃ t ≤ H, b d ≤ |loadedSum (M d) B t z|} ≤
      ∑ d ∈ Finset.univ.filter (fun d ↦ M d ≠ 0),
        2 * Real.exp (-(b d ^ 2 / (2 * G d ^ 2 * H))) := by
  classical
  have hset : {z | ∃ d, ∃ t ≤ H, b d ≤ |loadedSum (M d) B t z|} =
      ⋃ d ∈ Finset.univ.filter (fun d ↦ M d ≠ 0), {z | ∃ t ≤ H, b d ≤ |loadedSum (M d) B t z|} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · rintro ⟨d, t, ht, h⟩
      refine ⟨d, ?_, t, ht, h⟩
      intro hM
      simp [loadedSum, hM] at h
      linarith [hb d]
    · rintro ⟨d, -, t, ht, h⟩
      exact ⟨d, t, ht, h⟩
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
  have hMd : M d ≠ 0 := (Finset.mem_filter.mp hd).2
  have hne : loadNormSq (M d) ≠ 0 := by
    intro h0
    exact hMd (funext fun j ↦ eq_zero_of_loadNormSq_eq_zero h0 j)
  have ha : 0 < loadNormSq (M d) := lt_of_le_of_ne (loadNormSq_nonneg _) (Ne.symm hne)
  refine (loaded_excursion hB hind (M d) H hH (hb d)).trans ?_
  simp only [hne, ↓reduceIte]
  have hGsq : loadNormSq (M d) ≤ G d ^ 2 := by
    have h := hG d
    have h0 : 0 ≤ Real.sqrt (loadNormSq (M d)) := Real.sqrt_nonneg _
    calc loadNormSq (M d) = Real.sqrt (loadNormSq (M d)) ^ 2 := (Real.sq_sqrt ha.le).symm
      _ ≤ G d ^ 2 := pow_le_pow_left₀ h0 h 2
  have hHr : (0 : ℝ) < H := hH
  gcongr

end
end MindFormal
