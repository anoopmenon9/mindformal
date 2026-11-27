import MindFormal.Tools.A783TwiceDynkin.Identity
import MindFormal.Tools.A783TwiceDynkin.UnitCalculus
import MindFormal.Tools.GroupsWorld.StochasticMean
import MindFormal.Tools.GroupsWorld.EnergyDensity
set_option linter.style.header false

/-! **Even moments of a noise integral that starts at a cut, on an event known there.**

Let `N` be a bounded, everywhere-continuous, adapted version of the integral of a row whose
energy density is at most `S` on `(c,u]` and on the event `A`, and zero elsewhere, with `N`
zero off `A`. Itô's formula for `N^(2k)` stopped at a fixed time `v`, whose noise term has zero
mean, and induction on `k` give

  `∫_A N_v^(2k) ≤ (2k−1)!! · S^k · ((v ∧ u) − c)₊^k · μ(A)`.

The bound is relative to `μ(A)`: it is a conditional bound given the information at the cut. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration StieltjesParts
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {T : ℝ≥0}

/-- The double factorial `(2k−1)!!`. -/
def oddFact : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddFact k

theorem oddFact_nonneg (k : ℕ) : 0 ≤ oddFact k := by
  induction k with
  | zero => simp [oddFact]
  | succ k ih => simp only [oddFact]; positivity

/-- The length of `(c, v ∧ u]`. -/
def cutLength (c u v : ℝ≥0) : ℝ := max ((min v u : ℝ) - c) 0

theorem cutLength_nonneg (c u v : ℝ≥0) : 0 ≤ cutLength c u v := le_max_right _ _

omit mΩ [Countable J] [IsProbabilityMeasure μ] in
theorem localIntegral_zero_left (T : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    localIntegral T (fun _ ↦ (0 : ℝ)) g = 0 := by
  have hc : BoundedVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) (Icc 0 T) :=
    boundedVariationOn_const_real 0 _
  refine tendsto_nhds_unique (tendsto_rsum T hc continuousOn_const hg) ?_
  have h0 : rsum T (fun _ ↦ (0 : ℝ)) g = fun _ ↦ 0 := by
    funext n
    simp only [rsum, sub_self, mul_zero, Finset.sum_const_zero]
  rw [h0]
  exact tendsto_const_nhds

omit mΩ [Countable J] [IsProbabilityMeasure μ] in
/-- `∫_{(c,w]} (s − c)^k ds = (w − c)^(k+1)/(k+1)`. -/
theorem integral_pow_cut {c w : ℝ≥0} (hcw : c ≤ w) (k : ℕ) :
    ∫ s in Ioc c w, ((s : ℝ) - c) ^ k ∂timeMeasure = ((w : ℝ) - c) ^ (k + 1) / (k + 1) := by
  rw [setIntegral_timeMeasure_eq_interval (fun x ↦ (x - c) ^ k) hcw,
    intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ k), integral_pow, sub_self,
    zero_pow (Nat.succ_ne_zero k), sub_zero]

omit mΩ [Countable J] [IsProbabilityMeasure μ] in
theorem timeMeasure_Ioc_finite (a T : ℝ≥0) : IsFiniteMeasure (timeMeasure.restrict (Ioc a T)) := by
  refine isFiniteMeasure_restrict.mpr ?_
  exact ne_of_lt (measure_Ioc_lt_top (μ := timeMeasure))

/-- The hypotheses on a noise integral after a cut, on an event known there. -/
structure CutNoise (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (N : ℝ≥0 → Ω → ℝ) (A : Set Ω)
    (c u : ℝ≥0) (S : ℝ) where
  row : OriginalRow ℱ μ T J
  continuous : ∀ ω, Continuous fun s ↦ N s ω
  adapted : StronglyAdapted ℱ N
  zero : ∀ ω, N 0 ω = 0
  version : ∀ᵐ ω ∂μ, ∀ s, N s ω = rowCont hB T row s ω
  bound : ∃ D, ∀ s ω, |N s ω| ≤ D
  measurable_event : MeasurableSet A
  off : ∀ s ω, ω ∉ A → N s ω = 0
  energy_nonneg : 0 ≤ S
  energy : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
    rowEnergyDensity row (s, ω) ≤ A.indicator (fun _ ↦ (Ioc c u).indicator (fun _ ↦ S) s) ω

variable {N : ℝ≥0 → Ω → ℝ} {A : Set Ω} {c u : ℝ≥0} {S : ℝ}

omit [Countable J] in
theorem CutNoise.unit_adapted (h : CutNoise hB T N A c u S) (v : ℝ≥0) :
    StronglyAdapted ℱ (fun s ω (_ : Unit) ↦ N (min s v) ω) := by
  intro s
  have hm : StronglyMeasurable[ℱ s] (N (min s v)) :=
    (h.adapted (min s v)).mono (ℱ.mono (min_le_left _ _))
  exact (continuous_pi fun _ ↦ continuous_id).comp_stronglyMeasurable hm

omit [Countable J] in
theorem CutNoise.unit_continuous (h : CutNoise hB T N A c u S) (v : ℝ≥0) (ω : Ω) :
    Continuous fun s ↦ (fun (_ : Unit) ↦ N (min s v) ω) :=
  continuous_pi fun _ ↦ (h.continuous ω).comp (continuous_id.min continuous_const)

omit [Countable J] in
theorem CutNoise.unit_predictable (h : CutNoise hB T N A c u S) (v : ℝ≥0) :
    IsStronglyPredictable ℱ (fun s ω (_ : Unit) ↦ N (min s v) ω) :=
  (h.unit_adapted v).isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (h.unit_continuous v ω).continuousWithinAt

/-- **The even moments of the noise after the cut, relative to the event.** -/
theorem CutNoise.moment (h : CutNoise hB T N A c u S) (k : ℕ) :
    ∀ v ≤ T, ∫ ω in A, N v ω ^ (2 * k) ∂μ ≤ oddFact k * S ^ k * cutLength c u v ^ k * μ.real A := by
  obtain ⟨D, hD⟩ := h.bound
  induction k with
  | zero =>
    intro v _
    simp only [mul_zero, pow_zero, oddFact, one_mul, setIntegral_const, smul_eq_mul, mul_one,
      le_refl]
  | succ k ih =>
    intro v hv
    set m := 2 * (k + 1) with hm
    have hm1 : 1 ≤ m := by omega
    let Y : ℝ≥0 → Ω → Unit → ℝ := fun s ω _ ↦ N (min s v) ω
    let F : (Unit → ℝ) → ℝ := fun y ↦ y () ^ m
    have hcs := const_stopping (ℱ := ℱ) v
    let gv : OriginalRow ℱ μ T J := restrictRow T (stopSet (fun _ : Ω ↦ (v : WithTop ℝ≥0)))
      (measurableSet_stopSet hcs) h.row
    have hC : ∀ (i : Unit) s ω, |stateFirst F (Y s ω) i| ≤ m * D ^ (m - 1) := by
      intro i s ω
      cases i
      rw [unit_first, abs_mul, Nat.abs_cast, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hD _ _) _)
        (Nat.cast_nonneg _)
    have hYd : ∀ᵐ ω ∂μ, ∀ s (i : Unit), Y s ω i = (0 : Ω → Unit → ℝ) ω i +
        (fun (_ : Unit) (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) i s ω +
          rowCont hB T ((fun _ ↦ gv) i) s ω := by
      filter_upwards [h.version, rowCont_stopSet hB T h.row hcs] with ω h1 h2 s i
      simp only [Pi.zero_apply, zero_add, Y, gv]
      rw [h2 s, stopped_apply, h1]
    have hI := finiteRowIto_boundedGradient hB (unit_contDiff m) T (fun _ ↦ gv) 0
      (fun _ _ _ ↦ (0 : ℝ)) Y hYd measurable_const (fun _ _ ↦ measurable_const)
      (fun _ ↦ .of_forall fun _ ↦ continuousOn_const)
      (fun _ ↦ .of_forall fun _ ↦ boundedVariationOn_const_real 0 _) (h.unit_predictable v)
      (.of_forall (h.unit_continuous v)) hC
    -- the covariance term
    set Cov := fun ω ↦ finiteCovarianceTerm F T (fun _ ↦ gv) Y ω
    set Sto := finiteStochasticTerm hB T (unit_contDiff m) (h.unit_predictable v) hC
      (fun _ ↦ gv)
    have hid : ∀ᵐ ω ∂μ, N v ω ^ m = Sto ω + (1 / 2 : ℝ) * Cov ω := by
      filter_upwards [hI] with ω hω
      have hz : (finiteStieltjes F (fun s ↦ Y s ω) (fun s i ↦ (fun _ _ _ ↦ (0 : ℝ)) i s ω) T) =
          0 := by
        unfold finiteStieltjes
        refine Finset.sum_eq_zero fun i _ ↦ localIntegral_zero_left T ?_
        exact ((stateFirst_continuous (unit_contDiff m) i).comp
          (h.unit_continuous v ω)).continuousOn
      have e0 : Y 0 ω () = 0 := by
        change N (min 0 v) ω = 0
        have h0v : min (0 : ℝ≥0) v = 0 := min_eq_left (zero_le : (0 : ℝ≥0) ≤ v)
        rw [h0v, h.zero]
      have eT : Y T ω () = N v ω := by simp only [Y, min_eq_right hv]
      rw [hz] at hω
      rw [e0, eT, zero_pow (by omega : m ≠ 0), sub_zero, zero_add] at hω
      exact hω
    have hSto : Integrable Sto μ := finiteStochasticTerm_integrable hB T _ _ _ _
    have hSto0 : ∫ ω, Sto ω ∂μ = 0 := finiteStochasticTerm_integral_zero hB T _ _ _ _
    have hNm : ∀ s, Measurable (N s) := fun s ↦ ((h.adapted s).mono (ℱ.le s)).measurable
    have hNv : Integrable (fun ω ↦ N v ω ^ m) μ := by
      refine Integrable.of_bound (C := D ^ m) ((hNm v).pow_const m).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD v ω) m
    have hCovI : Integrable Cov μ := by
      refine ((hNv.sub hSto).const_mul 2).congr ?_
      filter_upwards [hid] with ω hω
      simp only [Pi.sub_apply]
      rw [hω]
      ring
    set w := min u v
    have hwv : w ≤ v := min_le_right _ _
    have hwT : w ≤ T := hwv.trans hv
    have hev : Even (m - 2) := ⟨k, by omega⟩
    -- the covariance term, path by path
    have hCovb : ∀ᵐ ω ∂μ, Cov ω ≤ (m * (m - 1 : ℕ) * S : ℝ) *
        ∫ s in Ioc c w, A.indicator (fun ω ↦ N s ω ^ (m - 2)) ω ∂timeMeasure := by
      filter_upwards [h.energy, restricted_cov (fun _ ↦ v) hcs h.row h.row,
        ae_integrableOn_section (rowCovDensity_integrable gv gv)] with ω hE hR hint
      have hcov : Cov ω = ∫ s in Ioc 0 T, (m * (m - 1 : ℕ) : ℝ) * N (min s v) ω ^ (m - 2) *
          rowCovDensity gv gv (s, ω) ∂timeMeasure := by
        simp only [Cov, finiteCovarianceTerm, Finset.univ_unique, Finset.sum_singleton]
        congr 1
        funext s
        rw [show (default : Unit) = () from rfl, unit_second]
      rw [hcov]
      have hb : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)),
          (m * (m - 1 : ℕ) : ℝ) * N (min s v) ω ^ (m - 2) * rowCovDensity gv gv (s, ω) ≤
            (m * (m - 1 : ℕ) * S : ℝ) *
              (Ioc c w).indicator (fun s ↦ A.indicator (fun ω ↦ N s ω ^ (m - 2)) ω) s := by
        filter_upwards [hE, hR] with s h1 h2
        rw [h2]
        have hpos : 0 ≤ (m * (m - 1 : ℕ) : ℝ) * N (min s v) ω ^ (m - 2) :=
          mul_nonneg (by positivity) (hev.pow_nonneg _)
        split_ifs with hsv
        · have he : rowCovDensity h.row h.row (s, ω) = rowEnergyDensity h.row (s, ω) := by
            rw [rowEnergyDensity_eq]
            simp only [rowCovDensity, sq]
          rw [he, min_eq_left hsv]
          refine (mul_le_mul_of_nonneg_left h1 (by rw [← min_eq_left hsv]; exact hpos)).trans ?_
          by_cases hA : ω ∈ A
          · by_cases hs : s ∈ Ioc c u
            · have hs' : s ∈ Ioc c w := ⟨hs.1, le_min hs.2 hsv⟩
              simp only [indicator_of_mem hA, indicator_of_mem hs, indicator_of_mem hs']
              ring_nf
              exact le_rfl
            · have hs' : s ∉ Ioc c w := fun h' ↦ hs ⟨h'.1, h'.2.trans (min_le_left _ _)⟩
              simp only [indicator_of_mem hA, indicator_of_notMem hs, indicator_of_notMem hs',
                mul_zero, le_refl]
          · simp only [indicator_of_notMem hA, mul_zero, indicator_zero, le_refl]
        · rw [mul_zero]
          have hs' : s ∉ Ioc c w := fun h' ↦ hsv (h'.2.trans hwv)
          rw [indicator_of_notMem hs', mul_zero]
      have hRHS : IntegrableOn (fun s ↦ (m * (m - 1 : ℕ) * S : ℝ) *
          (Ioc c w).indicator (fun s ↦ A.indicator (fun ω ↦ N s ω ^ (m - 2)) ω) s) (Ioc 0 T)
            timeMeasure := by
        have := timeMeasure_Ioc_finite 0 T
        refine Integrable.of_bound (C := |(m * (m - 1 : ℕ) * S : ℝ)| * D ^ (m - 2)) ?_
          (Eventually.of_forall fun s ↦ ?_)
        · refine (Measurable.const_mul ?_ _).aestronglyMeasurable
          refine Measurable.indicator ?_ measurableSet_Ioc
          by_cases hA : ω ∈ A
          · simp only [indicator_of_mem hA]
            exact ((h.continuous ω).pow _).measurable
          · simp only [indicator_of_notMem hA]
            exact measurable_const
        · rw [norm_mul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine (norm_indicator_le_norm_self _ _).trans ?_
          rw [Real.norm_eq_abs]
          by_cases hA : ω ∈ A
          · rw [indicator_of_mem hA, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hD s ω) _
          · rw [indicator_of_notMem hA, abs_zero]
            exact pow_nonneg ((abs_nonneg _).trans (hD s ω)) _
      have hLHS : IntegrableOn (fun s ↦ (m * (m - 1 : ℕ) : ℝ) * N (min s v) ω ^ (m - 2) *
          rowCovDensity gv gv (s, ω)) (Ioc 0 T) timeMeasure := by
        refine hint.bdd_mul (c := (m * (m - 1 : ℕ) : ℝ) * D ^ (m - 2)) ?_
          (Eventually.of_forall fun s ↦ ?_)
        · exact (continuous_const.mul (((h.continuous ω).comp
            (continuous_id.min continuous_const)).pow _)).measurable.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_pow]
          rw [show |((m : ℝ) * ((m - 1 : ℕ) : ℝ))| = (m : ℝ) * ((m - 1 : ℕ) : ℝ) from
            abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hD _ _) _)
            (by positivity)
      refine (integral_mono_ae hLHS hRHS hb).trans (le_of_eq ?_)
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ c) hwT)]
    have hAeq : ∫ ω in A, N v ω ^ m ∂μ = ∫ ω, N v ω ^ m ∂μ := by
      rw [← integral_indicator h.measurable_event]
      congr 1
      funext ω
      by_cases hA : ω ∈ A
      · rw [indicator_of_mem hA]
      · rw [indicator_of_notMem hA, h.off v ω hA, zero_pow (by omega : m ≠ 0)]
    have hmain : ∫ ω, N v ω ^ m ∂μ = (1 / 2 : ℝ) * ∫ ω, Cov ω ∂μ := by
      rw [integral_congr_ae hid, integral_add hSto (hCovI.const_mul _), hSto0,
        integral_const_mul, zero_add]
    have := timeMeasure_Ioc_finite c w
    have hjoint : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ≥0) ↦
        A.indicator (fun ω ↦ N s ω ^ (m - 2)) ω) := by
      have hN2 : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : Ω) ↦ N s ω ^ (m - 2)) :=
        measurable_uncurry_of_continuous_of_measurable (fun ω ↦ (h.continuous ω).pow _)
          fun s ↦ (hNm s).pow_const _
      have hsw : Measurable (fun p : Ω × ℝ≥0 ↦ N p.2 p.1 ^ (m - 2)) :=
        hN2.comp measurable_swap
      have hset : MeasurableSet (A ×ˢ (univ : Set ℝ≥0)) :=
        h.measurable_event.prod MeasurableSet.univ
      have heq : (Function.uncurry fun (ω : Ω) (s : ℝ≥0) ↦
          A.indicator (fun ω ↦ N s ω ^ (m - 2)) ω) =
          (A ×ˢ (univ : Set ℝ≥0)).indicator (fun p ↦ N p.2 p.1 ^ (m - 2)) := by
        funext p
        by_cases hA : p.1 ∈ A
        · have hp : p ∈ A ×ˢ (univ : Set ℝ≥0) := ⟨hA, mem_univ _⟩
          simp only [Function.uncurry, indicator_of_mem hA, indicator_of_mem hp]
        · have hp : p ∉ A ×ˢ (univ : Set ℝ≥0) := fun hm ↦ hA hm.1
          simp only [Function.uncurry, indicator_of_notMem hA, indicator_of_notMem hp]
      rw [heq]
      exact hsw.indicator hset
    have hjI : Integrable (Function.uncurry fun (ω : Ω) (s : ℝ≥0) ↦
        A.indicator (fun ω ↦ N s ω ^ (m - 2)) ω) (μ.prod (timeMeasure.restrict (Ioc c w))) := by
      refine Integrable.of_bound (C := D ^ (m - 2)) hjoint.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      simp only [Function.uncurry]
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD _ _) _
    have hΦI : Integrable (fun ω ↦ ∫ s in Ioc c w, A.indicator (fun ω ↦ N s ω ^ (m - 2)) ω
        ∂timeMeasure) μ := hjI.integral_prod_left
    have hΦ : ∫ ω, (∫ s in Ioc c w, A.indicator (fun ω ↦ N s ω ^ (m - 2)) ω ∂timeMeasure) ∂μ =
        ∫ s in Ioc c w, ∫ ω in A, N s ω ^ (m - 2) ∂μ ∂timeMeasure := by
      rw [integral_integral_swap hjI]
      congr 1
      funext s
      exact integral_indicator h.measurable_event
    have hih : ∫ s in Ioc c w, ∫ ω in A, N s ω ^ (m - 2) ∂μ ∂timeMeasure ≤
        ∫ s in Ioc c w, oddFact k * S ^ k * ((s : ℝ) - c) ^ k * μ.real A ∂timeMeasure := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs ↦ ?_
      · exact hjI.integral_prod_right.congr (Eventually.of_forall
            fun s ↦ integral_indicator h.measurable_event)
      · exact ((((NNReal.continuous_coe.sub continuous_const).pow k).const_mul _ |>.mul
          continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self
      · have hcl : cutLength c u s = (s : ℝ) - c := by
          have hsu : min (s : ℝ) (u : ℝ) = s :=
            min_eq_left (by exact_mod_cast hs.2.trans (min_le_left _ _))
          rw [cutLength, hsu, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hs.1.le))]
        have h1 := ih s ((hs.2.trans hwv).trans hv)
        rw [hcl, show 2 * k = m - 2 by omega] at h1
        exact h1
    rw [hAeq, hmain]
    by_cases hcw : c ≤ w
    · have hpow := integral_pow_cut hcw k
      have hcalc : ∫ s in Ioc c w, oddFact k * S ^ k * ((s : ℝ) - c) ^ k * μ.real A
          ∂timeMeasure = oddFact k * S ^ k * μ.real A * (((w : ℝ) - c) ^ (k + 1) / (k + 1)) := by
        rw [← hpow, ← integral_const_mul]
        congr 1
        funext s
        ring
      have hcl : cutLength c u v = (w : ℝ) - c := by
        have hw : min (v : ℝ) (u : ℝ) = w := by rw [min_comm]; exact (NNReal.coe_min u v).symm
        rw [cutLength, hw, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hcw))]
      have hS0 := h.energy_nonneg
      have hcov2 : ∫ ω, Cov ω ∂μ ≤ (m * (m - 1 : ℕ) * S : ℝ) *
          (oddFact k * S ^ k * μ.real A * (((w : ℝ) - c) ^ (k + 1) / (k + 1))) := by
        refine (integral_mono_ae hCovI (hΦI.const_mul _) hCovb).trans ?_
        rw [integral_const_mul, hΦ, ← hcalc]
        exact mul_le_mul_of_nonneg_left hih (by positivity)
      rw [hcl]
      have hm' : ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) = (2 * k + 2) * (2 * k + 1) := by
        rw [hm]; push_cast [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      calc (1 / 2 : ℝ) * ∫ ω, Cov ω ∂μ ≤ (1 / 2 : ℝ) * ((m * (m - 1 : ℕ) * S : ℝ) *
            (oddFact k * S ^ k * μ.real A * (((w : ℝ) - c) ^ (k + 1) / (k + 1)))) :=
          mul_le_mul_of_nonneg_left hcov2 (by norm_num)
        _ = oddFact (k + 1) * S ^ (k + 1) * ((w : ℝ) - c) ^ (k + 1) * μ.real A := by
          rw [hm']
          simp only [oddFact]
          field_simp
          ring
    · push Not at hcw
      have hempty : Ioc c w = ∅ := Ioc_eq_empty (not_lt.mpr hcw.le)
      have hcl : cutLength c u v = 0 := by
        have hw : min (v : ℝ) (u : ℝ) = w := by rw [min_comm]; exact (NNReal.coe_min u v).symm
        rw [cutLength, hw, max_eq_right (sub_nonpos.mpr (by exact_mod_cast hcw.le))]
      have hcov2 : ∫ ω, Cov ω ∂μ ≤ 0 := by
        refine (integral_mono_ae hCovI (hΦI.const_mul _) hCovb).trans (le_of_eq ?_)
        simp only [hempty, Measure.restrict_empty, integral_zero_measure, mul_zero, integral_zero]
      rw [hcl, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_mul]
      linarith

omit mΩ [Countable J] [IsProbabilityMeasure μ] in
/-- At a finite exit time the path is on the sphere or outside. -/
theorem exitTime_attained {I : Type*} [Fintype I] {Z : ℝ≥0 → Ω → I → ℝ} {R : ℝ≥0} {ω : Ω}
    (hc : Continuous fun t ↦ Z t ω) {e : ℝ≥0} (he : exitTime Z R ω = e) :
    (R : ℝ) ≤ ‖Z e ω‖ := by
  classical
  have hclosed : IsClosed {s : ℝ≥0 | (R : ℝ) ≤ ‖Z s ω‖} :=
    isClosed_le continuous_const (continuous_norm.comp hc)
  by_cases h : ∃ s, (R : ℝ) ≤ ‖Z s ω‖
  · simp only [exitTime, h, ↓reduceIte, WithTop.coe_inj] at he
    rw [← he]
    exact hclosed.csInf_mem h (OrderBot.bddBelow _)
  · simp only [exitTime, h, ↓reduceIte] at he
    exact absurd he WithTop.top_ne_coe

/-- The noise stopped at a stopping time is again a noise after the cut. -/
def CutNoise.stop (h : CutNoise hB T N A c u S) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) : CutNoise hB T (stoppedProcess N σ) A c u S where
  row := restrictRow T (stopSet σ) (measurableSet_stopSet hσ) h.row
  continuous ω := (h.continuous ω).comp (continuous_untopA_min (σ ω))
  adapted := h.adapted.stoppedProcess h.continuous hσ
  zero ω := by
    simp only [stoppedProcess]
    have : (min ((0 : ℝ≥0) : WithTop ℝ≥0) (σ ω)).untopA = 0 := by
      rw [min_eq_left (WithTop.coe_le_iff.mpr fun _ _ ↦ zero_le) ]
      rfl
    rw [this, h.zero]
  version := by
    filter_upwards [h.version, rowCont_stopSet hB T h.row hσ] with ω h1 h2 s
    rw [h2 s]
    simp only [stoppedProcess]
    rw [h1]
  bound := by
    obtain ⟨D, hD⟩ := h.bound
    exact ⟨D, fun s ω ↦ hD _ ω⟩
  measurable_event := h.measurable_event
  off s ω hω := h.off _ ω hω
  energy_nonneg := h.energy_nonneg
  energy := by
    have hz : ∀ᵐ z ∂(predMeasure ℱ μ T), rowEnergyDensity
        (restrictRow T (stopSet σ) (measurableSet_stopSet hσ) h.row) z ≤
          rowEnergyDensity h.row z := by
      filter_upwards [ae_all_iff.mpr fun j ↦ restrictRow_coeFn (stopSet σ)
        (measurableSet_stopSet hσ) h.row j] with z hz
      rw [rowEnergyDensity_eq, rowEnergyDensity_eq]
      simp only [hz]
      by_cases hzs : z ∈ stopSet σ
      · simp only [indicator_of_mem hzs, le_refl]
      · simp only [indicator_of_notMem hzs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, tsum_zero]
        exact tsum_nonneg fun j ↦ sq_nonneg _
    have hP : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | rowEnergyDensity
        (restrictRow T (stopSet σ) (measurableSet_stopSet hσ) h.row) z ≤
          rowEnergyDensity h.row z} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_le (rowEnergyDensity_measurable _) (rowEnergyDensity_measurable _)
    filter_upwards [ae_ae_of_ae_predMeasure hP hz, h.energy] with ω h1 h2
    filter_upwards [h1, h2] with s e1 e2 using e1.trans e2

/-- **The conditional exit bound**: the chance, on the event, that the noise after the cut
reaches `b` by the horizon is at most `15 S³ ℓ³ μ(A) / b⁶`, `ℓ` the length of `(c, u]`. -/
theorem CutNoise.maximal (h : CutNoise hB T N A c u S) {b : ℝ≥0} (hb : 0 < b) :
    μ.real {ω | ∃ s ≤ T, (b : ℝ) ≤ |N s ω|} ≤
      15 * S ^ 3 * cutLength c u T ^ 3 * μ.real A / (b : ℝ) ^ 6 := by
  set Z : ℝ≥0 → Ω → Unit → ℝ := fun s ω _ ↦ N s ω
  have hZc : ∀ ω, Continuous fun t ↦ Z t ω := fun ω ↦
    continuous_pi fun _ ↦ h.continuous ω
  have hZa : StronglyAdapted ℱ Z := fun s ↦
    (continuous_pi fun _ ↦ continuous_id).comp_stronglyMeasurable (h.adapted s)
  have hσ := isStoppingTime_exitTime hZa hZc b
  set σ := exitTime Z b
  have hs := h.stop hσ
  have hmom := hs.moment 3 T le_rfl
  have hnorm : ∀ s ω, ‖Z s ω‖ = |N s ω| := fun s ω ↦ by simp [Z]
  have hsub : {ω | ∃ s ≤ T, (b : ℝ) ≤ |N s ω|} ⊆
      {ω | (b : ℝ) ^ 6 ≤ stoppedProcess N σ T ω ^ (2 * 3)} := by
    intro ω ⟨s, hsT, hbs⟩
    have hle : σ ω ≤ T := (exitTime_le_iff (hZc ω) T).mpr ⟨s, hsT, by rw [hnorm]; exact hbs⟩
    obtain ⟨e, he⟩ : ∃ e : ℝ≥0, σ ω = e := by
      cases hσω : σ ω with
      | top => rw [hσω] at hle; exact absurd hle (not_le.mpr (WithTop.coe_lt_top T))
      | coe e => exact ⟨e, rfl⟩
    have heT : e ≤ T := by rw [he] at hle; exact_mod_cast hle
    have hatt := exitTime_attained (hZc ω) he
    rw [hnorm] at hatt
    have hval : stoppedProcess N σ T ω = N e ω := by
      simp only [stoppedProcess, he, ← WithTop.coe_min, min_eq_right heT]
      rfl
    change (b : ℝ) ^ 6 ≤ stoppedProcess N σ T ω ^ (2 * 3)
    rw [hval, show 2 * 3 = 6 by norm_num]
    calc (b : ℝ) ^ 6 ≤ |N e ω| ^ 6 := pow_le_pow_left₀ (NNReal.coe_nonneg b) hatt 6
      _ = N e ω ^ 6 := Even.pow_abs ⟨3, by norm_num⟩ _
  have hint : Integrable (fun ω ↦ stoppedProcess N σ T ω ^ (2 * 3)) μ := by
    obtain ⟨D, hD⟩ := hs.bound
    refine Integrable.of_bound (C := D ^ (2 * 3))
      (((hs.adapted T).mono (ℱ.le T)).measurable.pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD _ _) _
  have hA : ∫ ω in A, stoppedProcess N σ T ω ^ (2 * 3) ∂μ =
      ∫ ω, stoppedProcess N σ T ω ^ (2 * 3) ∂μ := by
    rw [← integral_indicator h.measurable_event]
    congr 1
    funext ω
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω, hs.off T ω hω]
      norm_num
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall fun ω ↦ (Even.pow_nonneg ⟨3, by norm_num⟩ _)) hint ((b : ℝ) ^ 6)
  have hb6 : (0 : ℝ) < (b : ℝ) ^ 6 := by positivity
  rw [le_div_iff₀ hb6]
  calc μ.real {ω | ∃ s ≤ T, (b : ℝ) ≤ |N s ω|} * (b : ℝ) ^ 6
      ≤ μ.real {ω | (b : ℝ) ^ 6 ≤ stoppedProcess N σ T ω ^ (2 * 3)} * (b : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) hb6.le
    _ ≤ ∫ ω, stoppedProcess N σ T ω ^ (2 * 3) ∂μ := by rw [mul_comm]; exact hcheb
    _ = ∫ ω in A, stoppedProcess N σ T ω ^ (2 * 3) ∂μ := hA.symm
    _ ≤ oddFact 3 * S ^ 3 * cutLength c u T ^ 3 * μ.real A := hmom
    _ = 15 * S ^ 3 * cutLength c u T ^ 3 * μ.real A := by norm_num [oddFact]

end
end MindFormal.A783TwiceDynkin
