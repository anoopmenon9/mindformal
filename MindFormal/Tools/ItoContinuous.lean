import MindFormal.Tools.ItoFiltration
import MindFormal.Tools.BrownianMaximal
import BrownianMotion.StochasticIntegral.DoobLp
set_option linter.style.header false

/-!
A continuous version of the integral of `ItoFiltration` as a process, adapted to the filtration
carrying the sources. The integrand is approximated by simple processes `Vₙ` with
`‖Vₙ - f‖ ≤ 2⁻ⁿ`. Each stopped elementary integral is a martingale whose path is continuous
wherever the source's path is. Doob's maximal inequality on finite grids, carried to the rational
grid of `[0,T]` by continuity of measure, and the Borel–Cantelli lemma make the approximants
almost surely uniformly Cauchy on `[0,T]`; their limit, frozen after `T`, is continuous almost
surely, known at each time, zero at time `0`, and at each time almost surely equal to
`∫₀^{t∧T} f dBʲ`. The route is Coelho's (`ItoIntegralProcessContinuousModification`,
`vendor/MathFin`, Apache-2.0, `vendor/NOTICE`), with the maximal inequality taken on the rational
grid so that the sources' paths need be continuous only almost surely, and the limit taken
measurably so that the version is adapted.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- Where the source's path is continuous, so is the stopped elementary integral. -/
theorem simpleIto_continuous (j : J) (V : SimpleProcess ℝ ℱ) {ω : Ω}
    (hω : Continuous fun t ↦ B j t ω) : Continuous fun t ↦ simpleIto B j V t ω := by
  have h : (fun t ↦ simpleIto B j V t ω) = fun t ↦ ∑ p ∈ V.value.support,
      V.value p ω * (B j (min p.2 t) ω - B j (min p.1 t) ω) :=
    funext fun t ↦ by rw [simpleIto_apply]; rfl
  rw [h]
  exact continuous_finsetSum _ fun p _ ↦ continuous_const.mul
    ((hω.comp (continuous_const.min continuous_id)).sub
      (hω.comp (continuous_const.min continuous_id)))

/-- **Doob's maximal inequality on the rational grid of `[0,T]`** for the stopped elementary
integral: the probability that it exceeds `ε` in absolute value at a rational time of `[0,T]` is
at most `ε⁻¹ E|∫ V dBʲ at T|`. -/
theorem simpleIto_grid_maximal [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (V : SimpleProcess ℝ ℱ) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ q : ℚ, ε < |simpleIto B j V (rationalGridTime T q) ω|}
      ≤ ε⁻¹ * ∫ ω, |simpleIto B j V T ω| ∂μ := by
  classical
  set M := simpleIto B j V
  have hsub := (simpleIto_martingale hB j V).submartingale_norm
  have hint : Integrable (fun ω ↦ |M T ω|) μ :=
    ((memLp_simpleIto hB j V T).integrable (by norm_num)).abs
  let E := fun s : Finset ℚ ↦ {ω | ∃ q ∈ s, ε < |M (rationalGridTime T q) ω|}
  have hd : Directed (· ⊆ ·) E := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · rintro ω ⟨q, hq, h⟩
      exact ⟨q, Finset.mem_union_left t hq, h⟩
    · rintro ω ⟨q, hq, h⟩
      exact ⟨q, Finset.mem_union_right s hq, h⟩
  have hu : {ω | ∃ q : ℚ, ε < |M (rationalGridTime T q) ω|} = ⋃ s, E s := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨{q}, q, Finset.mem_singleton_self q, hq⟩
    · rintro ⟨s, q, _, hq⟩
      exact ⟨q, hq⟩
  have hfin : ∀ s, μ (E s) ≤ ENNReal.ofReal (ε⁻¹ * ∫ ω, |M T ω| ∂μ) := by
    intro s
    set G := insert T (s.image (rationalGridTime T))
    have hGn : ∀ i ∈ G, i ≤ T := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hi
        exact min_le_right _ _
    have hTG : T ∈ G := Finset.mem_insert_self _ _
    set S := {ω | ε ≤ G.sup' ⟨T, hTG⟩ fun i ↦ ‖M i ω‖}
    have h : ε * μ.real S ≤ ∫ ω in S, ‖M T ω‖ ∂μ :=
      maximal_ineq_finset hsub (fun _ _ ↦ norm_nonneg _) ⟨ε, hε.le⟩ hGn hTG
    have hsubset : E s ⊆ S := by
      rintro ω ⟨q, hq, hlt⟩
      refine hlt.le.trans ?_
      rw [← Real.norm_eq_abs]
      exact Finset.le_sup' (fun i ↦ ‖M i ω‖)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
    have hS : ε * μ.real S ≤ ∫ ω, |M T ω| ∂μ := by
      refine h.trans ?_
      simp only [Real.norm_eq_abs]
      exact setIntegral_le_integral hint (ae_of_all _ fun ω ↦ abs_nonneg _)
    have hreal : μ.real (E s) ≤ ε⁻¹ * ∫ ω, |M T ω| ∂μ :=
      (measureReal_mono hsubset).trans ((le_inv_mul_iff₀ hε).mpr hS)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E s))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hb : μ {ω | ∃ q : ℚ, ε < |M (rationalGridTime T q) ω|}
      ≤ ENNReal.ofReal (ε⁻¹ * ∫ ω, |M T ω| ∂μ) := by
    rw [hu, hd.measure_iUnion]
    exact iSup_le hfin
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rwa [ENNReal.toReal_ofReal (by positivity)] at hr

/-- On a probability space the mean absolute value of the integral at the horizon is at most its
`L²` norm. -/
theorem integral_abs_simpleIto_le [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j : J) (T : ℝ≥0) (W : bdd ℱ T) :
    ∫ ω, |simpleIto B j W.val T ω| ∂μ ≤ ‖stoppedLM hB j T T W‖ := by
  have hf := memLp_simpleIto hB j W.val T
  have hfi := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp only [stoppedLM, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  simp only [← Real.norm_eq_abs]
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ norm_nonneg _),
    ofReal_integral_norm_eq_lintegral_enorm hfi,
    ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

/-! ### The approximating sequence -/

theorem exists_approx [IsFiniteMeasure μ] (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∃ V : ℕ → bdd ℱ T, ∀ n, ‖emb μ T (V n) - f‖ ≤ (2⁻¹ : ℝ) ^ n := by
  have hex : ∀ n : ℕ, ∃ V : bdd ℱ T, ‖emb μ T V - f‖ ≤ (2⁻¹ : ℝ) ^ n := fun n ↦ by
    obtain ⟨V, hV⟩ := (emb_denseRange (ℱ := ℱ) (μ := μ) T).exists_dist_lt f
      (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ n)
    exact ⟨V, by rw [← dist_eq_norm, dist_comm]; exact hV.le⟩
  choose V hV using hex
  exact ⟨V, hV⟩

/-- Simple processes ending by `T` within `2⁻ⁿ` of the integrand. -/
def approx [IsFiniteMeasure μ] (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) : ℕ → bdd ℱ T :=
  (exists_approx T f).choose

theorem approx_spec [IsFiniteMeasure μ] (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) (n : ℕ) :
    ‖emb μ T (approx T f n) - f‖ ≤ (2⁻¹ : ℝ) ^ n :=
  (exists_approx T f).choose_spec n

theorem norm_emb_approx_sub [IsFiniteMeasure μ] (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T))
    (n : ℕ) : ‖emb μ T (approx T f n - approx T f (n + 1))‖ ≤ 2 * (2⁻¹ : ℝ) ^ n := by
  rw [map_sub]
  calc ‖emb μ T (approx T f n) - emb μ T (approx T f (n + 1))‖
      ≤ ‖emb μ T (approx T f n) - f‖ + ‖f - emb μ T (approx T f (n + 1))‖ := by
        simpa using norm_add_le (emb μ T (approx T f n) - f) (f - emb μ T (approx T f (n + 1)))
    _ ≤ (2⁻¹ : ℝ) ^ n + (2⁻¹ : ℝ) ^ (n + 1) := by
        gcongr
        · exact approx_spec T f n
        · rw [norm_sub_rev]; exact approx_spec T f (n + 1)
    _ ≤ 2 * (2⁻¹ : ℝ) ^ n := by
        rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]

/-- The grid excursions of consecutive approximants have summable probabilities. -/
theorem summable_grid_excursion [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    Summable fun n ↦ μ.real {ω | ∃ q : ℚ, (3 / 4 : ℝ) ^ n
      < |simpleIto B j (approx T f n - approx T f (n + 1)).val (rationalGridTime T q) ω|} := by
  refine Summable.of_nonneg_of_le (fun n ↦ measureReal_nonneg) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (r := 2 / 3) (by norm_num) (by norm_num)).mul_left 2)
  set W := approx T f n - approx T f (n + 1)
  refine (simpleIto_grid_maximal hB j W.val T (by positivity : (0 : ℝ) < (3 / 4 : ℝ) ^ n)).trans ?_
  have hnorm : ∫ ω, |simpleIto B j W.val T ω| ∂μ ≤ 2 * (2⁻¹ : ℝ) ^ n := by
    refine (integral_abs_simpleIto_le hB j T W).trans ?_
    rw [norm_stoppedLM_horizon]
    exact norm_emb_approx_sub T f n
  calc ((3 / 4 : ℝ) ^ n)⁻¹ * ∫ ω, |simpleIto B j W.val T ω| ∂μ
      ≤ ((3 / 4 : ℝ) ^ n)⁻¹ * (2 * (2⁻¹ : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 2 * (2 / 3 : ℝ) ^ n := by
        rw [← inv_pow, mul_comm (2 : ℝ) ((2⁻¹ : ℝ) ^ n), ← mul_assoc, ← mul_pow,
          show ((3 / 4 : ℝ)⁻¹ * 2⁻¹) = 2 / 3 from by norm_num, mul_comm]

/-- **Borel–Cantelli**: almost surely, consecutive approximants eventually differ by at most
`(3/4)ⁿ` on the rational grid of `[0,T]`. -/
theorem ae_eventually_grid_small [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ q : ℚ,
      |simpleIto B j (approx T f n - approx T f (n + 1)).val (rationalGridTime T q) ω|
        ≤ (3 / 4 : ℝ) ^ n := by
  set A : ℕ → Set Ω := fun n ↦ {ω | ∃ q : ℚ, (3 / 4 : ℝ) ^ n
    < |simpleIto B j (approx T f n - approx T f (n + 1)).val (rationalGridTime T q) ω|}
  have hconv : (∑' n, μ (A n)) ≠ ∞ := by
    have heq : ∀ n, μ (A n) = ENNReal.ofReal (μ.real (A n)) :=
      fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ measureReal_nonneg)
      (summable_grid_excursion hB j T f)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hconv] with ω hω
  filter_upwards [hω] with n hn q
  simp only [A, Set.mem_ofPred_eq, not_exists, not_lt] at hn
  exact hn q

/-- **The approximants converge uniformly on `[0,T]`, almost surely.** Wherever the source's path
is continuous and the grid excursions are eventually small, consecutive approximants differ by at
most `(3/4)ⁿ` at every time of `[0,T]` from some `N` on. -/
theorem ae_eventually_small [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, (Continuous fun t ↦ B j t ω) ∧ ∃ N, ∀ n ≥ N, ∀ t ≤ T,
      |simpleIto B j (approx T f n).val t ω - simpleIto B j (approx T f (n + 1)).val t ω|
        ≤ (3 / 4 : ℝ) ^ n := by
  filter_upwards [(hB.brownian j).cont, ae_eventually_grid_small hB j T f] with ω hcont hω
  refine ⟨hcont, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have hsub : simpleIto B j (approx T f n).val t ω - simpleIto B j (approx T f (n + 1)).val t ω
      = simpleIto B j (approx T f n - approx T f (n + 1)).val t ω := by
    rw [Submodule.coe_sub, simpleIto_sub]
    rfl
  rw [hsub]
  by_contra hlt
  push Not at hlt
  have hc : Continuous fun s ↦ |simpleIto B j (approx T f n - approx T f (n + 1)).val s ω| :=
    (simpleIto_continuous j _ hcont).abs
  obtain ⟨q, hq⟩ := (continuous_crossing_rational_grid hc T ((3 / 4 : ℝ) ^ n)).mp ⟨t, ht, hlt⟩
  exact absurd (hN n hn q) (not_le.mpr hq)

/-! ### The continuous version -/

/-- The pathwise limit of the approximating stopped integrals. -/
def limitPath [IsFiniteMeasure μ] (B : J → ℝ≥0 → Ω → ℝ) (j : J) (T : ℝ≥0)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limUnder atTop fun n ↦ simpleIto B j (approx T f n).val t ω

/-- **The continuous version of `t ↦ ∫₀^{t∧T} f dBʲ`**: the pathwise limit, frozen after `T`. -/
def itoCont [IsFiniteMeasure μ] (B : J → ℝ≥0 → Ω → ℝ) (j : J) (T : ℝ≥0)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) (t : ℝ≥0) : Ω → ℝ :=
  limitPath B j T f (min t T)

/-- Almost surely the approximants converge to the limit path uniformly on `[0,T]`, and the limit
path is continuous on `[0,T]`. -/
theorem ae_tendstoUniformlyOn [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun n t ↦ simpleIto B j (approx T f n).val t ω)
        (fun t ↦ limitPath B j T f t ω) atTop (Set.Iic T) ∧
      ContinuousOn (fun t ↦ limitPath B j T f t ω) (Set.Iic T) := by
  filter_upwards [ae_eventually_small hB j T f] with ω ⟨hcont, N, hN⟩
  set F : ℕ → ℝ≥0 → ℝ := fun n t ↦ simpleIto B j (approx T f n).val t ω
  have hstep : ∀ t ≤ T, ∀ k, dist (F (k + N) t) (F (k + 1 + N) t)
      ≤ (3 / 4 : ℝ) ^ N * (3 / 4 : ℝ) ^ k := by
    intro t ht k
    rw [show k + 1 + N = (k + N) + 1 from by ring, dist_eq_norm, Real.norm_eq_abs]
    refine (hN (k + N) (Nat.le_add_left N k) t ht).trans (le_of_eq ?_)
    rw [pow_add]; ring
  have htends : ∀ t ≤ T, Tendsto (fun n ↦ F n t) atTop (𝓝 (limitPath B j T f t ω)) := by
    intro t ht
    have hcauchy : CauchySeq fun k ↦ F (k + N) t :=
      cauchySeq_of_le_geometric (3 / 4) ((3 / 4 : ℝ) ^ N) (by norm_num) (hstep t ht)
    have hc : CauchySeq fun n ↦ F n t := (cauchySeq_shift N).mp hcauchy
    exact hc.tendsto_limUnder
  have huniform : TendstoUniformlyOn F (fun t ↦ limitPath B j T f t ω) atTop (Set.Iic T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend0 : Tendsto (fun n ↦ 4 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 4 * 0 from by ring]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 4
    filter_upwards [eventually_ge_atTop N, htend0.eventually_lt_const hε] with n hn hnε
    intro t ht
    rw [Set.mem_Iic] at ht
    rw [dist_comm]
    have htn : Tendsto (fun k ↦ F (k + n) t) atTop (𝓝 (limitPath B j T f t ω)) :=
      (htends t ht).comp (tendsto_add_atTop_nat n)
    have hstep' : ∀ k, dist (F (k + n) t) (F (k + n + 1) t)
        ≤ (3 / 4 : ℝ) ^ n * (3 / 4 : ℝ) ^ k := by
      intro k
      rw [dist_eq_norm, Real.norm_eq_abs]
      refine (hN (k + n) (hn.trans (Nat.le_add_left n k)) t ht).trans (le_of_eq ?_)
      rw [pow_add]; ring
    have h0 := dist_le_of_le_geometric_of_tendsto₀ (3 / 4) ((3 / 4 : ℝ) ^ n) (by norm_num)
      (f := fun k ↦ F (k + n) t) (fun k ↦ by simpa only [add_right_comm] using hstep' k) htn
    simp only [zero_add] at h0
    refine lt_of_le_of_lt (h0.trans (le_of_eq ?_)) hnε
    rw [show (1 : ℝ) - 3 / 4 = 1 / 4 from by norm_num]; ring
  refine ⟨huniform, huniform.continuousOn (Eventually.of_forall fun n ↦ ?_).frequently⟩
  exact (simpleIto_continuous j _ hcont).continuousOn

/-- **The version is continuous**, almost surely, on all of `ℝ≥0`. -/
theorem itoCont_continuous [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, Continuous fun t ↦ itoCont B j T f t ω := by
  filter_upwards [ae_tendstoUniformlyOn hB j T f] with ω ⟨_, hcont⟩
  exact hcont.comp_continuous (continuous_id.min continuous_const)
    (fun t ↦ Set.mem_Iic.mpr (min_le_right t T))

/-- **The version is zero at time `0`**, for every sample. -/
theorem itoCont_zero [IsFiniteMeasure μ] (j : J) (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T))
    (ω : Ω) : itoCont B j T f 0 ω = 0 := by
  simp only [itoCont, limitPath, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T), simpleIto_zero_time,
    Pi.zero_apply]
  exact tendsto_const_nhds.limUnder_eq

/-- **The version is adapted**: at each time it is known from the filtration at that time. -/
theorem itoCont_adapted [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) : StronglyAdapted ℱ (itoCont B j T f) := by
  intro t
  have hm : ∀ n, StronglyMeasurable[ℱ t]
      (fun ω ↦ simpleIto B j (approx T f n).val (min t T) ω) := fun n ↦
    ((simpleIto_measurable hB j (approx T f n).val (min t T)).mono
      (ℱ.mono (min_le_left t T)) le_rfl).stronglyMeasurable
  let : MeasurableSpace Ω := ℱ t
  exact StronglyMeasurable.limUnder hm

/-- **The version**: at each time `t` it is almost surely the integral stopped at `t ∧ T`. -/
theorem itoCont_version [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) (t : ℝ≥0) :
    itoCont B j T f t =ᵐ[μ] itoAt hB j T (min t T) f := by
  set s := min t T
  set F : ℕ → Ω → ℝ := fun n ω ↦ simpleIto B j (approx T f n).val s ω
  have hFm : ∀ n, AEStronglyMeasurable (F n) μ :=
    fun n ↦ (memLp_simpleIto hB j (approx T f n).val s).aestronglyMeasurable
  have hG : TendstoInMeasure μ F atTop (itoCont B j T f t) := by
    refine tendstoInMeasure_of_tendsto_ae hFm ?_
    filter_upwards [ae_tendstoUniformlyOn hB j T f] with ω ⟨hu, _⟩
    exact hu.tendsto_at (Set.mem_Iic.mpr (min_le_right t T))
  have hsa : Tendsto (fun n ↦ emb μ T (approx T f n)) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg _) (approx_spec T f)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hLp : Tendsto (fun n ↦ stoppedLM hB j T s (approx T f n)) atTop
      (𝓝 (itoAt hB j T s f)) := by
    have hrw : (fun n ↦ stoppedLM hB j T s (approx T f n))
        = fun n ↦ itoAt hB j T s (emb μ T (approx T f n)) :=
      funext fun n ↦ (itoAt_emb hB j T s (approx T f n)).symm
    rw [hrw]
    exact ((itoAt hB j T s).continuous.tendsto f).comp hsa
  have heLp : Tendsto (fun n ↦ eLpNorm (F n - ⇑(itoAt hB j T s f)) 2 μ) atTop (𝓝 0) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F
      (fun n ↦ memLp_simpleIto hB j (approx T f n).val s) (⇑(itoAt hB j T s f))
      (Lp.memLp _)).mp ?_
    simp only [Lp.toLp_coeFn]
    exact hLp
  have hH : TendstoInMeasure μ F atTop (⇑(itoAt hB j T s f)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp
  exact tendstoInMeasure_ae_unique hG hH

/-! ### The vector version -/

/-- The continuous version of the vector integral `Σⱼ ∫₀^{t∧T} fⱼ dBʲ`. -/
def itoVecCont [Fintype J] [IsFiniteMeasure μ] (B : J → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, itoCont B j T (f j) t ω

/-- **The vector version**: continuous almost surely, zero at `0`, adapted, and at each time
almost surely the sum over the sources of the integrals stopped at `t ∧ T`. -/
theorem itoVecCont_spec [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    (∀ᵐ ω ∂μ, Continuous fun t ↦ itoVecCont B T f t ω) ∧
      (∀ ω, itoVecCont B T f 0 ω = 0) ∧
      StronglyAdapted ℱ (itoVecCont B T f) ∧
      ∀ t, itoVecCont B T f t =ᵐ[μ] fun ω ↦ ∑ j, (itoAt hB j T (min t T) (f j) : Ω → ℝ) ω := by
  refine ⟨?_, fun ω ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr fun j ↦ itoCont_continuous hB j T (f j)] with ω hω
    exact continuous_finsetSum _ fun j _ ↦ hω j
  · simp only [itoVecCont, itoCont_zero, Finset.sum_const_zero]
  · exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ itoCont_adapted hB j T (f j) t
  · filter_upwards [ae_all_iff.mpr fun j ↦ itoCont_version hB j T (f j) t] with ω hω
    exact Finset.sum_congr rfl fun j _ ↦ hω j

end ItoFiltration
end
end MindFormal
