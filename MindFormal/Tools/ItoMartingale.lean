import MindFormal.Tools.ItoContinuous
set_option linter.style.header false

/-!
The integral of `ItoFiltration` stopped at a time `s`, on one filtration carrying several Brownian
sources. Its pairing is the pairing of the integrands cut to `(0,s]`: `⟪∫₀ˢ f dBʲ, ∫₀ˢ g dBᵏ⟫` is
`∫_{(0,s]×Ω} f g` for one source and `0` for two different sources, so the vector integral stopped
at `s` has squared norm the sum of the cut integrands' squared norms, at most `min s T · σ̄²` when
the squares of the integrand's entries sum to at most `σ̄²`. The continuous version of the vector
integral (`itoVecCont`) is a martingale for the filtration. The pairing is the rectangle pairing of
`BrownianFiltration` applied to increments stopped at `s`; the martingale property passes from the
elementary integrals to the integral by density.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-! ### The integrand cut to `(0,s]` -/

/-- The strip `(0,s] × Ω`. -/
def cutSet (s : ℝ≥0) : Set (ℝ≥0 × Ω) := Set.Ioc 0 s ×ˢ Set.univ

theorem measurableSet_cutSet (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    MeasurableSet[ℱ.predictable] (cutSet (Ω := Ω) s) :=
  measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 s MeasurableSet.univ

/-- The integrand cut to `(0,s]`: the same function, in `L²` of the integrand measure restricted
to `(0,s] × Ω`. -/
def cut (μ : Measure Ω) (T s : ℝ≥0) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 ((predMeasure ℱ μ T).restrict (cutSet s)) :=
  LpToLpRestrictCLM (ℝ≥0 × Ω) ℝ ℝ (predMeasure ℱ μ T) 2 (cutSet s)

/-- The pairing of two cut integrands is the integral of their product over `(0,s] × Ω`. -/
theorem cut_inner (T s : ℝ≥0) (f g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⟪cut μ T s f, cut μ T s g⟫_ℝ = ∫ z in cutSet s, f z * g z ∂(predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (cutSet s) f,
    LpToLpRestrictCLM_coeFn ℝ (cutSet s) g] with z hf hg
  change ⟪(LpToLpRestrictCLM (ℝ≥0 × Ω) ℝ ℝ (predMeasure ℱ μ T) 2 (cutSet s) f : ℝ≥0 × Ω → ℝ) z,
    (LpToLpRestrictCLM (ℝ≥0 × Ω) ℝ ℝ (predMeasure ℱ μ T) 2 (cutSet s) g : ℝ≥0 × Ω → ℝ) z⟫_ℝ = _
  rw [hf, hg, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
  simp only [RCLike.re_to_real]
  ring

/-- The squared norm of a cut integrand is the integral of its square over `(0,s] × Ω`. -/
theorem norm_cut_sq (T s : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ‖cut μ T s f‖ ^ 2 = ∫ z in cutSet s, f z ^ 2 ∂(predMeasure ℱ μ T) := by
  rw [← real_inner_self_eq_norm_sq, cut_inner]
  simp only [sq]

/-- The strip `(0,s] × Ω` has measure `min s T` for the integrand measure on `[0,T]`. -/
theorem predMeasure_cutSet [IsProbabilityMeasure μ] (T s : ℝ≥0) :
    (predMeasure ℱ μ T).real (cutSet s) = (min s T : ℝ) := by
  rw [Measure.real_def, predMeasure, trim_measurableSet_eq _ (measurableSet_cutSet ℱ s), cutSet,
    Measure.prod_prod, measure_univ, mul_one, MathFin.ItoIntegralCLM.timeMeasure_T,
    Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self,
    MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
    ENNReal.toReal_ofReal (NNReal.coe_nonneg _), NNReal.coe_min]

/-- **The cut bound.** When the squares of the integrand's entries sum to at most `σ̄²` almost
everywhere, the cut integrands' squared norms sum to at most `min s T · σ̄²`. -/
theorem sum_norm_cut_sq_le [Fintype J] [IsProbabilityMeasure μ] (T s : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {σ : ℝ}
    (hf : ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f k z) ^ 2 ≤ σ ^ 2) :
    ∑ k, ‖cut μ T s (f k)‖ ^ 2 ≤ (min s T : ℝ) * σ ^ 2 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hint : ∀ k, IntegrableOn (fun z ↦ (f k z) ^ 2) (cutSet s) (predMeasure ℱ μ T) :=
    fun k ↦ (Lp.memLp (f k)).integrable_sq.integrableOn
  simp_rw [norm_cut_sq]
  rw [← integral_finsetSum _ fun k _ ↦ hint k]
  calc ∫ z in cutSet s, ∑ k, (f k z) ^ 2 ∂(predMeasure ℱ μ T)
      ≤ ∫ _ in cutSet s, σ ^ 2 ∂(predMeasure ℱ μ T) :=
        integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hint k) (integrable_const _)
          (ae_restrict_of_ae hf)
    _ = (min s T : ℝ) * σ ^ 2 := by
        rw [setIntegral_const, predMeasure_cutSet, smul_eq_mul]

/-! ### The stopped pairing on simple processes -/

/-- One term of the stopped pairing. For `v` known at `a` and `w` known at `c`, both bounded, the
pairing of `v` times the increment of source `j` over `(a,b]` and `w` times the increment of source
`k` over `(c,d]`, both stopped at `s`, is `E[vw]` times the length of `(a,b] ∩ (c,d] ∩ (0,s]` for
one source, and `0` for two different sources. -/
theorem stopped_rect_pairing [DecidableEq J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j k : J) {v w : Ω → ℝ} {a b c d : ℝ≥0}
    (hv : Measurable[ℱ a] v) (hw : Measurable[ℱ c] w) {Cv Cw : ℝ} (hvb : ∀ z, |v z| ≤ Cv)
    (hwb : ∀ z, |w z| ≤ Cw) (hab : a ≤ b) (hcd : c ≤ d) (s : ℝ≥0) :
    ∫ z, (v z * (B j (min b s) z - B j (min a s) z))
        * (w z * (B k (min d s) z - B k (min c s) z)) ∂μ
      = if j = k then (∫ z, v z * w z ∂μ) * max 0 (min (min (b : ℝ) d) s - max (a : ℝ) c)
        else 0 := by
  by_cases has : a ≤ s
  · by_cases hcs : c ≤ s
    · have hm : min (min (b : ℝ) s) (min (d : ℝ) s) = min (min (b : ℝ) d) s :=
        le_antisymm
          (le_min (le_min ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_right _ _).trans (min_le_left _ _)))
            ((min_le_left _ _).trans (min_le_right _ _)))
          (le_min (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))
            (le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)))
      rw [min_eq_left has, min_eq_left hcs,
        hB.rect_pairing j k hv hw hvb hwb (le_min hab has) (le_min hcd hcs), NNReal.coe_min,
        NNReal.coe_min, hm]
    · push Not at hcs
      have h0 : ∀ z, B k (min d s) z - B k (min c s) z = 0 := fun z ↦ by
        rw [min_eq_right hcs.le, min_eq_right (hcs.le.trans hcd), sub_self]
      have hneg : min (min (b : ℝ) d) s - max (a : ℝ) c ≤ 0 := by
        have : (s : ℝ) < c := by exact_mod_cast hcs
        linarith [min_le_right (min (b : ℝ) d) s, le_max_right (a : ℝ) c]
      simp only [h0, mul_zero, integral_zero, max_eq_left hneg, ite_self]
  · push Not at has
    have h0 : ∀ z, B j (min b s) z - B j (min a s) z = 0 := fun z ↦ by
      rw [min_eq_right has.le, min_eq_right (has.le.trans hab), sub_self]
    have hneg : min (min (b : ℝ) d) s - max (a : ℝ) c ≤ 0 := by
      have : (s : ℝ) < a := by exact_mod_cast has
      linarith [min_le_right (min (b : ℝ) d) s, le_max_left (a : ℝ) c]
    simp only [h0, mul_zero, zero_mul, integral_zero, max_eq_left hneg, ite_self]

/-- One band of a simple process, its increment stopped at `s`, is square-integrable. -/
theorem memLp_band_at [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (V : SimpleProcess ℝ ℱ) {p : ℝ≥0 × ℝ≥0} (hp : p ∈ V.value.support) (s : ℝ≥0) :
    MemLp (fun ω ↦ V.value p ω * (B j (min p.2 s) ω - B j (min p.1 s) ω)) 2 μ := by
  by_cases ht : p.1 ≤ s
  · rw [min_eq_left ht]
    exact hB.memLp_mul_increment j (le_min (V.le_of_mem_support_value p hp) ht)
      (V.measurable_value p) (memLp_value V p)
  · push Not at ht
    have h1 : min p.1 s = s := min_eq_right ht.le
    have h2 : min p.2 s = s := min_eq_right (ht.le.trans (V.le_of_mem_support_value p hp))
    simp only [h1, h2, sub_self, mul_zero]
    exact memLp_const 0

/-- **The stopped pairing of two elementary integrals**, against sources `j` and `k`: the double
sum over their bands of the sample correlation times the overlap of the intervals inside `(0,s]`
for one source, `0` for two different sources. -/
theorem simpleIto_pairing_at [DecidableEq J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j k : J) (V W : SimpleProcess ℝ ℱ) (s : ℝ≥0) :
    ∫ ω, simpleIto B j V s ω * simpleIto B k W s ω ∂μ
      = if j = k then ∑ p ∈ V.value.support, ∑ q ∈ W.value.support,
          (∫ ω, V.value p ω * W.value q ω ∂μ)
            * max 0 (min (min (p.2 : ℝ) q.2) s - max (p.1 : ℝ) q.1) else 0 := by
  set a : ℝ≥0 × ℝ≥0 → Ω → ℝ := fun p ω ↦ V.value p ω * (B j (min p.2 s) ω - B j (min p.1 s) ω)
  set b : ℝ≥0 × ℝ≥0 → Ω → ℝ := fun q ω ↦ W.value q ω * (B k (min q.2 s) ω - B k (min q.1 s) ω)
  have hint : ∀ p ∈ V.value.support, ∀ q ∈ W.value.support,
      Integrable (fun ω ↦ a p ω * b q ω) μ := fun p hp q hq ↦
    (memLp_band_at hB j V hp s).integrable_mul (memLp_band_at hB k W hq s)
  calc ∫ ω, simpleIto B j V s ω * simpleIto B k W s ω ∂μ
      = ∫ ω, ∑ p ∈ V.value.support, ∑ q ∈ W.value.support, a p ω * b q ω ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        change simpleIto B j V s ω * simpleIto B k W s ω = _
        rw [simpleIto_apply, simpleIto_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
    _ = ∑ p ∈ V.value.support, ∑ q ∈ W.value.support, ∫ ω, a p ω * b q ω ∂μ := by
        rw [integral_finsetSum _ fun p hp ↦ integrable_finsetSum _ fun q hq ↦ hint p hp q hq]
        exact Finset.sum_congr rfl fun p hp ↦ integral_finsetSum _ fun q hq ↦ hint p hp q hq
    _ = ∑ p ∈ V.value.support, ∑ q ∈ W.value.support,
          (if j = k then (∫ ω, V.value p ω * W.value q ω ∂μ)
            * max 0 (min (min (p.2 : ℝ) q.2) s - max (p.1 : ℝ) q.1) else 0) := by
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
        exact stopped_rect_pairing hB j k (V.measurable_value p) (W.measurable_value q)
          (fun ω ↦ by rw [← Real.norm_eq_abs]; exact V.value_le_valueBound p ω)
          (fun ω ↦ by rw [← Real.norm_eq_abs]; exact W.value_le_valueBound q ω)
          (V.le_of_mem_support_value p hp) (W.le_of_mem_support_value q hq) s
    _ = _ := by
        split_ifs <;> simp

/-! ### The cut pairing on simple processes -/

/-- The product of two bands, integrated against Lebesgue measure on `(0,T']` times `μ`: the
sample correlation times the length of the two intervals' overlap inside `(0,T']`. -/
theorem integral_band_mul_cut [SFinite μ] (T' : ℝ≥0) (p q : ℝ≥0 × ℝ≥0) (X Y : Ω → ℝ) :
    ∫ z, MathFin.ItoIntegralL2.elemIntegrand p.1 p.2 X z
        * MathFin.ItoIntegralL2.elemIntegrand q.1 q.2 Y z
        ∂((MathFin.ItoIntegralCLM.timeMeasure_T T').prod μ)
      = (∫ ω, X ω * Y ω ∂μ) * max 0 (min (min (p.2 : ℝ) q.2) T' - max (p.1 : ℝ) q.1) := by
  have hfun : (fun z : ℝ≥0 × Ω ↦ MathFin.ItoIntegralL2.elemIntegrand p.1 p.2 X z
        * MathFin.ItoIntegralL2.elemIntegrand q.1 q.2 Y z)
      = fun z ↦ ((Set.Ioc p.1 p.2 ∩ Set.Ioc q.1 q.2).indicator (1 : ℝ≥0 → ℝ) z.1)
          * (X z.2 * Y z.2) := by
    funext z
    by_cases h1 : z.1 ∈ Set.Ioc p.1 p.2 <;> by_cases h2 : z.1 ∈ Set.Ioc q.1 q.2 <;>
      simp [MathFin.ItoIntegralL2.elemIntegrand, h1, h2, Set.mem_inter_iff]
  rw [hfun, integral_prod_mul (fun i ↦ (Set.Ioc p.1 p.2 ∩ Set.Ioc q.1 q.2).indicator
    (1 : ℝ≥0 → ℝ) i) (fun ω ↦ X ω * Y ω), mul_comm]
  congr 1
  rw [integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Measure.real_def,
    MathFin.ItoIntegralCLM.timeMeasure_T,
    Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc),
    Set.Ioc_inter_Ioc, Set.Ioc_inter_Ioc, MathFin.ItoIntegralL2.timeMeasure_Ioc,
    ENNReal.toReal_ofReal', max_comm, max_eq_left (zero_le : (0 : ℝ≥0) ≤ max p.1 q.1),
    NNReal.coe_min, NNReal.coe_min, NNReal.coe_max]

/-- The integral of the product of two simple processes against Lebesgue measure on `(0,T']`
times `μ`: the double sum over their bands of the sample correlation times the overlap of the
intervals inside `(0,T']`. -/
theorem integral_uncurry_mul_cut [IsFiniteMeasure μ] (T' : ℝ≥0) (V W : SimpleProcess ℝ ℱ) :
    ∫ z, Function.uncurry ⇑V z * Function.uncurry ⇑W z
        ∂((MathFin.ItoIntegralCLM.timeMeasure_T T').prod μ)
      = ∑ p ∈ V.value.support, ∑ q ∈ W.value.support,
          (∫ ω, V.value p ω * W.value q ω ∂μ)
            * max 0 (min (min (p.2 : ℝ) q.2) T' - max (p.1 : ℝ) q.1) := by
  set ν := (MathFin.ItoIntegralCLM.timeMeasure_T T').prod μ
  have hnull : ∀ᵐ z ∂ν, z.1 ≠ 0 := by
    rw [Filter.eventually_iff, mem_ae_iff,
      show {z : ℝ≥0 × Ω | z.1 ≠ 0}ᶜ = {(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω) from by ext z; simp,
      Measure.prod_prod, timeMeasure_T_singleton, zero_mul]
  have hsq : ∀ᵐ z ∂ν, Function.uncurry ⇑V z * Function.uncurry ⇑W z
      = ∑ p ∈ V.value.support, ∑ q ∈ W.value.support,
          MathFin.ItoIntegralL2.elemIntegrand p.1 p.2 (V.value p) z
            * MathFin.ItoIntegralL2.elemIntegrand q.1 q.2 (W.value q) z := by
    filter_upwards [hnull] with z hz
    rw [uncurry_eq_sum_bands V hz, uncurry_eq_sum_bands W hz, Finset.sum_mul_sum]
  have hm : ∀ (r : ℝ≥0 × ℝ≥0) (X : SimpleProcess ℝ ℱ),
      Measurable (MathFin.ItoIntegralL2.elemIntegrand r.1 r.2 (X.value r)) := fun r X ↦
    ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul
      (((X.measurable_value r).mono (ℱ.le r.1) le_rfl).comp measurable_snd)
  have hb : ∀ (r : ℝ≥0 × ℝ≥0) (X : SimpleProcess ℝ ℱ) (z : ℝ≥0 × Ω),
      ‖MathFin.ItoIntegralL2.elemIntegrand r.1 r.2 (X.value r) z‖ ≤ X.valueBound := by
    intro r X z
    rw [MathFin.ItoIntegralL2.elemIntegrand, norm_mul]
    calc ‖(Set.Ioc r.1 r.2).indicator (fun _ ↦ (1 : ℝ)) z.1‖ * ‖X.value r z.2‖
        ≤ 1 * X.valueBound := by
          gcongr
          · by_cases h : z.1 ∈ Set.Ioc r.1 r.2 <;> simp [h]
          · exact X.value_le_valueBound r z.2
      _ = X.valueBound := one_mul _
  have hint : ∀ p q : ℝ≥0 × ℝ≥0, Integrable (fun z ↦
      MathFin.ItoIntegralL2.elemIntegrand p.1 p.2 (V.value p) z
        * MathFin.ItoIntegralL2.elemIntegrand q.1 q.2 (W.value q) z) ν := fun p q ↦
    Integrable.of_bound ((hm p V).mul (hm q W)).aestronglyMeasurable
      (V.valueBound * W.valueBound) (Eventually.of_forall fun z ↦ by
        rw [norm_mul]
        exact mul_le_mul (hb p V z) (hb q W z) (norm_nonneg _) V.valueBound_nonneg)
  rw [integral_congr_ae hsq,
    integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hint p q]
  exact Finset.sum_congr rfl fun q _ ↦ integral_band_mul_cut T' p q _ _

/-- **The pairing of two cut simple integrands** ending by `T`: the double sum over their bands of
the sample correlation times the overlap of the intervals inside `(0,s]`. -/
theorem cut_emb_inner [IsFiniteMeasure μ] (T s : ℝ≥0) (V W : bdd ℱ T) :
    ⟪cut μ T s (emb μ T V), cut μ T s (emb μ T W)⟫_ℝ
      = ∑ p ∈ V.val.value.support, ∑ q ∈ W.val.value.support,
          (∫ ω, V.val.value p ω * W.val.value q ω ∂μ)
            * max 0 (min (min (p.2 : ℝ) q.2) s - max (p.1 : ℝ) q.1) := by
  have hsm : StronglyMeasurable[ℱ.predictable]
      (fun z ↦ Function.uncurry ⇑V.val z * Function.uncurry ⇑W.val z) :=
    V.val.isStronglyPredictable.mul W.val.isStronglyPredictable
  have hfun : ∫ z in cutSet s, (emb μ T V : ℝ≥0 × Ω → ℝ) z * (emb μ T W : ℝ≥0 × Ω → ℝ) z
        ∂(predMeasure ℱ μ T)
      = ∫ z in cutSet s, Function.uncurry ⇑V.val z * Function.uncurry ⇑W.val z
        ∂(predMeasure ℱ μ T) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [coeFn_emb T V, coeFn_emb T W] with z hV hW
    rw [hV, hW]
  rw [cut_inner, hfun, predMeasure, ← setIntegral_trim ℱ.predictable_le_prod hsm
    (measurableSet_cutSet ℱ s), cutSet, ← Measure.restrict_prod_eq_prod_univ,
    MathFin.ItoIntegralCLM.timeMeasure_T, Measure.restrict_restrict measurableSet_Ioc,
    Set.Ioc_inter_Ioc, max_self, ← MathFin.ItoIntegralCLM.timeMeasure_T,
    integral_uncurry_mul_cut]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hpT : min (p.2 : ℝ) q.2 ≤ T :=
    (min_le_left _ _).trans (by exact_mod_cast V.property p hp)
  rw [NNReal.coe_min, ← min_assoc, min_eq_left ((min_le_left _ _).trans hpT)]

/-! ### The stopped integral: its pairing and isometry -/

/-- The pairing of two stopped elementary integrals, as elements of `L²(μ)`. -/
theorem stoppedLM_inner_cut [DecidableEq J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (j k : J) (T s : ℝ≥0) (V W : bdd ℱ T) :
    ⟪stoppedLM hB j T s V, stoppedLM hB k T s W⟫_ℝ
      = if j = k then ⟪cut μ T s (emb μ T V), cut μ T s (emb μ T W)⟫_ℝ else 0 := by
  rw [L2.inner_def, cut_emb_inner, ← simpleIto_pairing_at hB j k V.val W.val s]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stoppedLM hB j T s V, coeFn_stoppedLM hB k T s W] with ω hV hW
  rw [hV, hW, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
  simp only [RCLike.re_to_real]
  ring

/-- **The stopped pairing with the cross terms**: on one filtration carrying the sources, the
integrals of `f` against source `j` and of `g` against source `k`, both stopped at `s`, pair as
the integrands cut to `(0,s]` for one source and as `0` for two different sources. -/
theorem itoAt_inner [DecidableEq J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j k : J) (T s : ℝ≥0) (f g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⟪itoAt hB j T s f, itoAt hB k T s g⟫_ℝ
      = if j = k then ⟪cut μ T s f, cut μ T s g⟫_ℝ else 0 := by
  refine (emb_denseRange (ℱ := ℱ) (μ := μ) T).induction_on₂
    (p := fun f g ↦ ⟪itoAt hB j T s f, itoAt hB k T s g⟫_ℝ
      = if j = k then ⟪cut μ T s f, cut μ T s g⟫_ℝ else 0) ?_ ?_ f g
  · refine isClosed_eq ?_ ?_
    · exact ((itoAt hB j T s).continuous.comp continuous_fst).inner
        ((itoAt hB k T s).continuous.comp continuous_snd)
    · split_ifs
      · exact ((cut μ T s).continuous.comp continuous_fst).inner
          ((cut μ T s).continuous.comp continuous_snd)
      · exact continuous_const
  · intro V W
    simp only [itoAt_emb]
    exact stoppedLM_inner_cut hB j k T s V W

/-- **The stopped isometry**: the integral stopped at `s` has the norm of its integrand cut to
`(0,s]`. -/
theorem itoAt_norm [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J) (T s : ℝ≥0)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) : ‖itoAt hB j T s f‖ = ‖cut μ T s f‖ := by
  classical
  have h := itoAt_inner hB j j T s f f
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- **The stopped isometry of the vector integral**: stopped at `s`, its squared norm is the sum of
the cut integrands' squared norms; the cross terms of different sources vanish. -/
theorem itoVecAt_norm_sq [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T s : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ‖∑ j, itoAt hB j T s (f j)‖ ^ 2 = ∑ j, ‖cut μ T s (f j)‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [itoAt_inner, ite_eq_left rfl, real_inner_self_eq_norm_sq]
  · intro k _ hkj
    rw [itoAt_inner, ite_eq_right (Ne.symm hkj)]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-! ### The martingale property -/

/-- Over a set known at `s`, the integral stopped at a later time `t` has the same mean as the
integral stopped at `s`. -/
theorem setIntegral_itoAt [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) {F : Set Ω} (hF : MeasurableSet[ℱ s] F)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∫ ω in F, (itoAt hB j T t f : Ω → ℝ) ω ∂μ = ∫ ω in F, (itoAt hB j T s f : Ω → ℝ) ω ∂μ := by
  have hF' : MeasurableSet F := ℱ.le s F hF
  have hμF : μ F ≠ ∞ := measure_ne_top μ F
  rw [← L2.inner_indicatorConstLp_one hF' hμF, ← L2.inner_indicatorConstLp_one hF' hμF]
  refine (emb_denseRange (ℱ := ℱ) (μ := μ) T).induction_on
    (p := fun f ↦ ⟪indicatorConstLp 2 hF' hμF (1 : ℝ), itoAt hB j T t f⟫_ℝ
      = ⟪indicatorConstLp 2 hF' hμF (1 : ℝ), itoAt hB j T s f⟫_ℝ) f ?_ ?_
  · exact isClosed_eq (continuous_const.inner (itoAt hB j T t).continuous)
      (continuous_const.inner (itoAt hB j T s).continuous)
  · intro V
    rw [L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one, itoAt_emb, itoAt_emb,
      integral_congr_ae (ae_restrict_of_ae (coeFn_stoppedLM hB j T t V)),
      integral_congr_ae (ae_restrict_of_ae (coeFn_stoppedLM hB j T s V))]
    exact ((simpleIto_martingale hB j V.val).setIntegral_eq hst hF).symm

/-- **The continuous version of the vector integral is a martingale** for the filtration carrying
the sources. -/
theorem itoVecCont_martingale [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    Martingale (itoVecCont B T f) ℱ μ := by
  obtain ⟨-, -, hadapt, hver⟩ := itoVecCont_spec hB T f
  have hsum : ∀ t, Integrable (fun ω ↦ ∑ j, (itoAt hB j T (min t T) (f j) : Ω → ℝ) ω) μ :=
    fun t ↦ integrable_finsetSum _ fun j _ ↦
      (Lp.memLp (itoAt hB j T (min t T) (f j))).integrable one_le_two
  have hint : ∀ t, Integrable (itoVecCont B T f t) μ := fun t ↦ (hsum t).congr (hver t).symm
  refine ⟨hadapt, fun s t hst ↦ ?_⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun F _ _ ↦ (hint s).integrableOn) (fun F hF _ ↦ ?_) (hadapt s).aestronglyMeasurable
  rw [integral_congr_ae (ae_restrict_of_ae (hver s)),
    integral_congr_ae (ae_restrict_of_ae (hver t)),
    integral_finsetSum _ fun j _ ↦
      ((Lp.memLp (itoAt hB j T (min s T) (f j))).integrable one_le_two).integrableOn,
    integral_finsetSum _ fun j _ ↦
      ((Lp.memLp (itoAt hB j T (min t T) (f j))).integrable one_le_two).integrableOn]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases le_total s T with hsT | hTs
  · exact (setIntegral_itoAt hB j T (min_le_min_right T hst) (F := F)
      (by rwa [min_eq_left hsT]) (f j)).symm
  · rw [min_eq_right hTs, min_eq_right (hTs.trans hst)]

end ItoFiltration
end
end MindFormal
