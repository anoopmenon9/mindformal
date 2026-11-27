import MindFormal.Tools.BrownianFiltration
import MathFin.Foundations.ItoIntegralCLM
set_option linter.style.header false

/-!
The Itô integral on one filtration carrying several Brownian sources (`BrownianFiltration`), on a
horizon `[0,T]`. For each source `j`, the integral of a predictable integrand in `L²(dt ⊗ P)` is a
continuous linear map into `L²(P)`, with the polarized isometry `⟪∫ f dBʲ, ∫ g dBᵏ⟫ = ⟪f, g⟫` for
one source and `0` for two different sources; the vector integral `Σⱼ ∫ fⱼ dBʲ` has squared norm
`Σⱼ ‖fⱼ‖²`; and `t ↦ ∫₀ᵗ f dBʲ` is defined for every `t` as the same extension of the elementary
integral stopped at `t`. The construction is Coelho's for one source in its natural filtration
(`vendor/MathFin`, `ItoIntegralCLM` and `ItoIntegralProcessGeneral`, Apache-2.0, `vendor/NOTICE`),
re-stated for a general filtration: simple processes ending by `T` are dense in the predictable
`L²` (Dynkin's π-λ theorem over the predictable rectangles), the elementary integral pairs as the
integrands do (the rectangle pairing of `BrownianFiltration`), and `LinearMap.extendOfNorm`
extends it.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal InnerProductSpace

namespace ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### The integrand space -/

/-- The measure of the integrand space on `[0,T]`: Lebesgue measure on `(0,T]` times `μ`, on the
predictable σ-algebra of `ℱ`. -/
def predMeasure (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0) :=
  ((MathFin.ItoIntegralCLM.timeMeasure_T T).prod μ).trim ℱ.predictable_le_prod

instance (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℝ≥0) :
    IsFiniteMeasure (predMeasure ℱ μ T) := by
  unfold predMeasure
  infer_instance

/-- The integrand measure is the predictable trace of Lebesgue measure times `μ`, restricted to
`(0,T] × Ω`. -/
theorem predMeasure_eq_restrict (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) [SFinite μ] (T : ℝ≥0) :
    predMeasure ℱ μ T = ((MathFin.ItoIntegralL2.timeMeasure.prod μ).trim
      ℱ.predictable_le_prod).restrict (Set.Ioc 0 T ×ˢ Set.univ) := by
  change ((MathFin.ItoIntegralCLM.timeMeasure_T T).prod μ).trim ℱ.predictable_le_prod = _
  unfold MathFin.ItoIntegralCLM.timeMeasure_T
  rw [Measure.restrict_prod_eq_prod_univ, ← restrict_trim ℱ.predictable_le_prod _
    (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)]

/-- The predictable rectangles generate the predictable σ-algebra. -/
theorem generateFrom_rectangles (ℱ : Filtration ℝ≥0 mΩ) :
    MeasurableSpace.generateFrom ℱ.predictableRectangles = ℱ.predictable := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro S (⟨F₀, hF₀, rfl⟩ | ⟨a, b, _hab, F, hF, rfl⟩)
    · exact measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) hF₀
    · exact measurableSet_predictable_Ioc_prod (𝓕 := ℱ) a b hF
  · apply measurableSpace_le_predictable_of_measurableSet
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        (Filtration.singletonBot_prod_mem_predictableRectangles _ hA)
    · intro i A hA
      obtain ⟨seq, _hmono, htends⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop ℝ≥0
      have h_Ioi : (Set.Ioi i : Set ℝ≥0) = ⋃ n : ℕ, Set.Ioc i (seq n) := by
        ext s
        simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
        refine ⟨fun his ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
        rw [Filter.tendsto_atTop_atTop] at htends
        obtain ⟨n, hn⟩ := htends s
        exact ⟨n, his, hn n le_rfl⟩
      rw [h_Ioi, Set.iUnion_prod_const]
      exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
        (Filtration.Ioc_prod_mem_predictableRectangles _ i (seq n) hA)

variable {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}

/-! ### Simple processes ending by `T` and their embedding -/

/-- The simple processes whose intervals all end by `T`. -/
def bdd (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) : Submodule ℝ (SimpleProcess ℝ ℱ) where
  carrier := {V | ∀ p ∈ V.value.support, p.2 ≤ T}
  add_mem' {V W} hV hW p hp := by
    rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h
    · exact hV p h
    · exact hW p h
  zero_mem' p hp := absurd hp (by simp)
  smul_mem' c V hV p hp := hV p (Finsupp.support_smul hp)

/-- A simple process is square-integrable for the integrand measure. -/
theorem memLp_uncurry [IsFiniteMeasure μ] (T : ℝ≥0) (V : SimpleProcess ℝ ℱ) :
    MemLp (Function.uncurry ⇑V) 2 (predMeasure ℱ μ T) := by
  obtain ⟨C, hC⟩ := V.coe_bounded
  exact MemLp.of_bound V.isStronglyPredictable.aestronglyMeasurable C
    (Eventually.of_forall fun z ↦ hC z.1 z.2)

theorem uncurry_coe_add (V W : SimpleProcess ℝ ℱ) :
    Function.uncurry ⇑(V + W) = Function.uncurry ⇑V + Function.uncurry ⇑W := by
  rw [SimpleProcess.coe_add]; rfl

theorem uncurry_coe_smul (c : ℝ) (V : SimpleProcess ℝ ℱ) :
    Function.uncurry ⇑(c • V) = c • Function.uncurry ⇑V := by
  rw [SimpleProcess.coe_smul]; rfl

/-- The embedding of the simple processes ending by `T` into the integrand space. -/
def emb (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℝ≥0) :
    bdd ℱ T →ₗ[ℝ] Lp ℝ 2 (predMeasure ℱ μ T) where
  toFun V := (memLp_uncurry T V.val).toLp _
  map_add' V W := by
    change (memLp_uncurry T ((V + W) : bdd ℱ T).val).toLp _ = _
    rw [Submodule.coe_add, ← MemLp.toLp_add (memLp_uncurry T V.val) (memLp_uncurry T W.val)]
    congr 1
    exact uncurry_coe_add V.val W.val
  map_smul' c V := by
    change (memLp_uncurry T ((c • V) : bdd ℱ T).val).toLp _ = _
    rw [Submodule.coe_smul, RingHom.id_apply, ← MemLp.toLp_const_smul c (memLp_uncurry T V.val)]
    congr 1
    exact uncurry_coe_smul c V.val

theorem coeFn_emb [IsFiniteMeasure μ] (T : ℝ≥0) (V : bdd ℱ T) :
    ⇑(emb μ T V) =ᵐ[predMeasure ℱ μ T] Function.uncurry ⇑V.val :=
  (memLp_uncurry T V.val).coeFn_toLp

/-- Off the time origin a simple process is the sum of its bands. -/
theorem uncurry_eq_sum_bands (V : SimpleProcess ℝ ℱ) {z : ℝ≥0 × Ω} (hz : z.1 ≠ 0) :
    Function.uncurry ⇑V z
      = ∑ p ∈ V.value.support, MathFin.ItoIntegralL2.elemIntegrand p.1 p.2 (V.value p) z := by
  change ⇑V z.1 z.2 = _
  rw [SimpleProcess.apply_eq, Set.indicator_of_notMem (by simpa using hz), zero_add, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MathFin.ItoIntegralL2.elemIntegrand, Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- Lebesgue measure on `(0,T]` charges no single time. -/
theorem timeMeasure_T_singleton (T a : ℝ≥0) : MathFin.ItoIntegralCLM.timeMeasure_T T {a} = 0 := by
  rw [MathFin.ItoIntegralCLM.timeMeasure_T, Measure.restrict_apply (measurableSet_singleton a)]
  exact measure_mono_null Set.inter_subset_left (MathFin.ItoIntegralL2.timeMeasure_singleton a)

/-- The product of two bands, integrated: the sample correlation times the overlap of the two
time intervals, for intervals ending by `T`. -/
theorem integral_band_mul [SFinite μ] (T : ℝ≥0) (p q : ℝ≥0 × ℝ≥0) (hp : p.2 ≤ T) (X Y : Ω → ℝ) :
    ∫ z, MathFin.ItoIntegralL2.elemIntegrand p.1 p.2 X z
        * MathFin.ItoIntegralL2.elemIntegrand q.1 q.2 Y z
        ∂((MathFin.ItoIntegralCLM.timeMeasure_T T).prod μ)
      = (∫ ω, X ω * Y ω ∂μ) * max 0 ((min (p.2 : ℝ) q.2) - max (p.1 : ℝ) q.1) := by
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
  have hsub : Set.Ioc p.1 p.2 ∩ Set.Ioc q.1 q.2 ⊆ Set.Ioc 0 T := fun x hx ↦
    ⟨lt_of_le_of_lt bot_le hx.1.1, hx.1.2.trans hp⟩
  rw [integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Measure.real_def,
    MathFin.ItoIntegralCLM.timeMeasure_T,
    Measure.restrict_apply (measurableSet_Ioc.inter measurableSet_Ioc),
    Set.inter_eq_left.mpr hsub, MathFin.ItoIntegralL2.timeMeasure_Ioc_inter,
    ENNReal.toReal_ofReal', max_comm]

/-- The inner product of two embedded simple processes is the integral of their product for
Lebesgue measure on `(0,T]` times `μ`. -/
theorem emb_inner_eq_integral [IsFiniteMeasure μ] (T : ℝ≥0) (V W : bdd ℱ T) :
    ⟪emb μ T V, emb μ T W⟫_ℝ = ∫ z, Function.uncurry ⇑V.val z * Function.uncurry ⇑W.val z
      ∂((MathFin.ItoIntegralCLM.timeMeasure_T T).prod μ) := by
  have hsm : StronglyMeasurable[ℱ.predictable]
      (fun z ↦ Function.uncurry ⇑V.val z * Function.uncurry ⇑W.val z) :=
    V.val.isStronglyPredictable.mul W.val.isStronglyPredictable
  rw [integral_trim ℱ.predictable_le_prod hsm]
  change _ = ∫ z, Function.uncurry ⇑V.val z * Function.uncurry ⇑W.val z ∂(predMeasure ℱ μ T)
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_emb T V, coeFn_emb T W] with z hV hW
  rw [hV, hW, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
  simp only [RCLike.re_to_real]
  ring

/-- **The inner product of two embedded simple processes**: the double sum over their bands of
the sample correlation times the overlap of the time intervals. -/
theorem emb_inner [IsFiniteMeasure μ] (T : ℝ≥0) (V W : bdd ℱ T) :
    ⟪emb μ T V, emb μ T W⟫_ℝ
      = ∑ p ∈ V.val.value.support, ∑ q ∈ W.val.value.support,
          (∫ ω, V.val.value p ω * W.val.value q ω ∂μ)
            * max 0 ((min (p.2 : ℝ) q.2) - max (p.1 : ℝ) q.1) := by
  set ν := (MathFin.ItoIntegralCLM.timeMeasure_T T).prod μ
  rw [emb_inner_eq_integral]
  have hnull : ∀ᵐ z ∂ν, z.1 ≠ 0 := by
    rw [Filter.eventually_iff, mem_ae_iff,
      show {z : ℝ≥0 × Ω | z.1 ≠ 0}ᶜ = {(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω) from by ext z; simp,
      Measure.prod_prod, timeMeasure_T_singleton, zero_mul]
  have hsq : ∀ᵐ z ∂ν, Function.uncurry ⇑V.val z * Function.uncurry ⇑W.val z
      = ∑ p ∈ V.val.value.support, ∑ q ∈ W.val.value.support,
          MathFin.ItoIntegralL2.elemIntegrand p.1 p.2 (V.val.value p) z
            * MathFin.ItoIntegralL2.elemIntegrand q.1 q.2 (W.val.value q) z := by
    filter_upwards [hnull] with z hz
    rw [uncurry_eq_sum_bands V.val hz, uncurry_eq_sum_bands W.val hz, Finset.sum_mul_sum]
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
      MathFin.ItoIntegralL2.elemIntegrand p.1 p.2 (V.val.value p) z
        * MathFin.ItoIntegralL2.elemIntegrand q.1 q.2 (W.val.value q) z) ν := fun p q ↦
    Integrable.of_bound ((hm p V.val).mul (hm q W.val)).aestronglyMeasurable
      (V.val.valueBound * W.val.valueBound) (Eventually.of_forall fun z ↦ by
        rw [norm_mul]
        exact mul_le_mul (hb p V.val z) (hb q W.val z) (norm_nonneg _) V.val.valueBound_nonneg)
  rw [integral_congr_ae hsq,
    integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hint p q]
  exact Finset.sum_congr rfl fun q _ ↦ integral_band_mul T p q (V.property p hp) _ _

/-! ### Density of the simple processes -/

/-- The simple process of the rectangle `(a,b] × F`, `F` known at `a`, `b ≤ T`. -/
def rect {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) :
    bdd ℱ T :=
  ⟨(ElementaryPredictableSet.IocProd a b hF).indicator (1 : ℝ), fun p hp ↦ by
    have h_I_eq : (ElementaryPredictableSet.IocProd a b hF).I = {(a, b)} := by
      change (if a ≤ b then ({(a, b)} : Finset _) else ∅) = _
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
    have h_in_I : p ∈ (ElementaryPredictableSet.IocProd a b hF).I := by
      by_contra hp_not
      apply Finsupp.mem_support_iff.mp hp
      change ((ElementaryPredictableSet.IocProd a b hF).indicator 1).value p = 0
      simp [ElementaryPredictableSet.indicator, Finsupp.onFinset_apply, hp_not]
    rw [h_I_eq, Finset.mem_singleton] at h_in_I
    rcases h_in_I with rfl
    exact hbT⟩

theorem uncurry_rect {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) :
    Function.uncurry ⇑(rect hab hbT hF : bdd ℱ T).val
      = (Set.Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) := by
  funext ⟨t, ω⟩
  change ⇑((ElementaryPredictableSet.IocProd a b hF).indicator (1 : ℝ)) t ω
      = (Set.Ioc a b ×ˢ F).indicator (fun _ ↦ (1 : ℝ)) (t, ω)
  rw [ElementaryPredictableSet.coe_indicator, ElementaryPredictableSet.coe_IocProd a b hF]
  rfl

theorem inner_emb_rect [IsFiniteMeasure μ] {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω}
    (hF : MeasurableSet[ℱ a] F) (g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⟪emb μ T (rect hab hbT hF), g⟫_ℝ = ∫ z in Set.Ioc a b ×ˢ F, g z ∂(predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [L2.inner_def]
  have h_ae : ∀ᵐ z ∂(predMeasure ℱ μ T),
      (⟪(emb μ T (rect hab hbT hF) : ℝ≥0 × Ω → ℝ) z, (g : ℝ≥0 × Ω → ℝ) z⟫_ℝ : ℝ)
        = (Set.Ioc a b ×ˢ F).indicator (fun z ↦ (g : ℝ≥0 × Ω → ℝ) z) z := by
    filter_upwards [coeFn_emb T (rect hab hbT hF)] with z hz
    rw [hz, uncurry_rect hab hbT hF, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp only [RCLike.re_to_real]
    by_cases hz_in : z ∈ Set.Ioc a b ×ˢ F <;> simp [hz_in]
  rw [integral_congr_ae h_ae]
  exact integral_indicator (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) a b hF)

theorem setIntegral_inter_support [IsFiniteMeasure μ] {T : ℝ≥0} (g : ℝ≥0 × Ω → ℝ)
    (R : Set (ℝ≥0 × Ω)) (hR : MeasurableSet[ℱ.predictable] R) :
    ∫ z in R, g z ∂(predMeasure ℱ μ T)
      = ∫ z in R ∩ (Set.Ioc 0 T ×ˢ Set.univ), g z ∂(predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hS : MeasurableSet (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ
  have h1 : (predMeasure ℱ μ T).restrict R
      = (predMeasure ℱ μ T).restrict (R ∩ Set.Ioc 0 T ×ˢ Set.univ) := by
    rw [predMeasure_eq_restrict, Measure.restrict_restrict hR,
      Measure.restrict_restrict (hR.inter hS),
      Set.inter_assoc, Set.inter_self]
  change ∫ z, g z ∂((predMeasure ℱ μ T).restrict R)
      = ∫ z, g z ∂((predMeasure ℱ μ T).restrict (R ∩ Set.Ioc 0 T ×ˢ Set.univ))
  rw [h1]

/-- An integrable function whose integral vanishes over every predictable rectangle has vanishing
integral over every predictable set (Dynkin's π-λ theorem). -/
theorem setIntegral_eq_zero_of_rect [IsFiniteMeasure μ] (T : ℝ≥0) {g : ℝ≥0 × Ω → ℝ}
    (hg : Integrable g (predMeasure ℱ μ T))
    (h_orth : ∀ R ∈ ℱ.predictableRectangles, ∫ z in R, g z ∂(predMeasure ℱ μ T) = 0)
    (s : Set (ℝ≥0 × Ω)) (hs : MeasurableSet[ℱ.predictable] s) :
    ∫ z in s, g z ∂(predMeasure ℱ μ T) = 0 := by
  have h_total : ∫ z, g z ∂(predMeasure ℱ μ T) = 0 := by
    by_cases hT : 0 < T
    · have hR : Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) ∈ ℱ.predictableRectangles :=
        Or.inr ⟨0, T, hT, Set.univ, MeasurableSet.univ, rfl⟩
      have hS : MeasurableSet[ℱ.predictable] (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω)) :=
        measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ
      have hSc : (predMeasure ℱ μ T) (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω))ᶜ = 0 := by
        rw [predMeasure_eq_restrict, Measure.restrict_apply (MeasurableSet.compl hS),
          Set.compl_inter_self]
        exact measure_empty
      have h_Sc : ∫ z in (Set.Ioc 0 T ×ˢ Set.univ)ᶜ, g z ∂(predMeasure ℱ μ T) = 0 :=
        setIntegral_measure_zero g hSc
      have h_S := h_orth _ hR
      have h_split := integral_add_compl (μ := predMeasure ℱ μ T) (f := g) hS hg
      linarith
    · push Not at hT
      have hT0 : T = 0 := le_antisymm hT bot_le
      have h_zero : predMeasure ℱ μ T = 0 := by
        subst hT0
        unfold predMeasure MathFin.ItoIntegralCLM.timeMeasure_T
        rw [Set.Ioc_self, Measure.restrict_empty, Measure.zero_prod, zero_trim]
      rw [h_zero, integral_zero_measure]
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ ∫ z in s, g z ∂(predMeasure ℱ μ T) = 0)
    (h_eq := (generateFrom_rectangles ℱ).symm)
    (h_inter := (Filtration.isSetSemiring_predictableRectangles ℱ).isPiSystem)
    (empty := setIntegral_empty) (basic := fun R hR ↦ h_orth R hR) (compl := ?_) (iUnion := ?_) s hs
  · intro S hS hPS
    have h_split := integral_add_compl (μ := predMeasure ℱ μ T) (f := g) hS hg
    linarith
  · intro f hf hfm hf_zero
    rw [integral_iUnion hfm hf hg.integrableOn]
    simp [hf_zero]

/-- **Density**: the simple processes ending by `T` are dense in the integrand space. -/
theorem emb_denseRange [IsFiniteMeasure μ] (T : ℝ≥0) : DenseRange (emb (ℱ := ℱ) μ T) := by
  suffices h_orth_bot : (LinearMap.range (emb (ℱ := ℱ) μ T))ᗮ = ⊥ by
    rw [denseRange_iff_closure_range, ← LinearMap.coe_range (emb (ℱ := ℱ) μ T),
      ← Submodule.topologicalClosure_coe, Submodule.topologicalClosure_eq_top_iff.mpr h_orth_bot,
      Submodule.top_coe]
  rw [Submodule.eq_bot_iff]
  intro g h_mem
  rw [Submodule.mem_orthogonal] at h_mem
  have h_orth : ∀ R ∈ ℱ.predictableRectangles, ∫ z in R, g z ∂(predMeasure ℱ μ T) = 0 := by
    intro R hR
    rcases hR with ⟨F₀, hF₀, rfl⟩ | ⟨a, b, _hab, F, hF, rfl⟩
    · have h_R : MeasurableSet[ℱ.predictable] ({(⊥ : ℝ≥0)} ×ˢ F₀) :=
        measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) hF₀
      rw [setIntegral_inter_support g _ h_R]
      have h_empty : ({(⊥ : ℝ≥0)} ×ˢ F₀) ∩ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) = ∅ := by
        rw [Set.prod_inter_prod,
          show ({(⊥ : ℝ≥0)} ∩ Set.Ioc 0 T : Set ℝ≥0) = ∅ by ext x; simp, Set.empty_prod]
      rw [h_empty, setIntegral_empty]
    · have h_R : MeasurableSet[ℱ.predictable] (Set.Ioc a b ×ˢ F) :=
        measurableSet_predictable_Ioc_prod (𝓕 := ℱ) a b hF
      rw [setIntegral_inter_support g _ h_R]
      have h_inter : (Set.Ioc a b ×ˢ F) ∩ (Set.Ioc 0 T ×ˢ (Set.univ : Set Ω))
          = Set.Ioc (max a 0) (min b T) ×ˢ F := by
        ext ⟨t, ω⟩
        simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, hω⟩, ⟨h3, h4⟩⟩
          exact ⟨⟨max_lt h1 h3, le_min h2 h4⟩, hω⟩
        · rintro ⟨⟨h1, h2⟩, hω⟩
          refine ⟨⟨⟨(le_max_left _ _).trans_lt h1, h2.trans (min_le_left _ _)⟩, hω⟩, ?_⟩
          exact ⟨(le_max_right _ _).trans_lt h1, h2.trans (min_le_right _ _)⟩
      rw [h_inter, show max a 0 = a from max_eq_left bot_le]
      by_cases hab' : a ≤ min b T
      · rw [← inner_emb_rect hab' (min_le_right _ _) hF g]
        exact h_mem _ ⟨rect hab' (min_le_right _ _) hF, rfl⟩
      · push Not at hab'
        rw [Set.Ioc_eq_empty (not_lt.mpr hab'.le), Set.empty_prod, setIntegral_empty]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine (Lp.eq_zero_iff_ae_eq_zero (f := g)).mpr ?_
  exact Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun _ _ _ ↦ ((Lp.memLp g).integrable one_le_two).integrableOn)
    (fun s hs _ ↦ setIntegral_eq_zero_of_rect T ((Lp.memLp g).integrable one_le_two) h_orth s hs)

/-! ### The elementary integral against one source -/

variable {J : Type*} {B : J → ℝ≥0 → Ω → ℝ}

/-- The elementary integral of a simple process against source `j`, stopped at time `t`. -/
def simpleIto (B : J → ℝ≥0 → Ω → ℝ) (j : J) (V : SimpleProcess ℝ ℱ) (t : ℝ≥0) : Ω → ℝ :=
  SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ) V (B j) t

theorem simpleIto_apply (j : J) (V : SimpleProcess ℝ ℱ) (t : ℝ≥0) (ω : Ω) :
    simpleIto B j V t ω
      = V.value.sum fun p v ↦ v ω * (B j (min p.2 t) ω - B j (min p.1 t) ω) := by
  simp only [simpleIto, SimpleProcess.integral, ContinuousLinearMap.mul_apply']
  exact Finsupp.sum_congr fun p _ ↦ rfl

theorem simpleIto_add (j : J) (V W : SimpleProcess ℝ ℱ) (t : ℝ≥0) :
    simpleIto B j (V + W) t = simpleIto B j V t + simpleIto B j W t := by
  funext ω
  simp only [simpleIto, SimpleProcess.integral_add_left, Pi.add_apply]

theorem simpleIto_smul (j : J) (c : ℝ) (V : SimpleProcess ℝ ℱ) (t : ℝ≥0) :
    simpleIto B j (c • V) t = c • simpleIto B j V t := by
  funext ω
  simp only [simpleIto, SimpleProcess.integral_smul_left, Pi.smul_apply]

theorem simpleIto_sub (j : J) (V W : SimpleProcess ℝ ℱ) (t : ℝ≥0) :
    simpleIto B j (V - W) t = simpleIto B j V t - simpleIto B j W t := by
  funext ω
  simp only [simpleIto, SimpleProcess.integral_sub_left, Pi.sub_apply]

/-- Past every right endpoint the stopped integral is the full increment sum. -/
theorem simpleIto_of_le (j : J) (V : SimpleProcess ℝ ℱ) {t : ℝ≥0}
    (ht : ∀ p ∈ V.value.support, p.2 ≤ t) (ω : Ω) :
    simpleIto B j V t ω = V.value.sum fun p v ↦ v ω * (B j p.2 ω - B j p.1 ω) := by
  rw [simpleIto_apply]
  refine Finsupp.sum_congr fun p hp ↦ ?_
  rw [min_eq_left (ht p hp), min_eq_left ((V.le_of_mem_support_value p hp).trans (ht p hp))]

@[simp] theorem simpleIto_zero_time (j : J) (V : SimpleProcess ℝ ℱ) : simpleIto B j V 0 = 0 := by
  funext ω
  rw [simpleIto_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  simp

/-- The stopped integral is known at its time. -/
theorem simpleIto_measurable (hB : BrownianFiltration μ ℱ B) (j : J) (V : SimpleProcess ℝ ℱ)
    (t : ℝ≥0) : Measurable[ℱ t] (simpleIto B j V t) := by
  rw [show simpleIto B j V t = fun ω ↦ ∑ p ∈ V.value.support,
        V.value p ω * (B j (min p.2 t) ω - B j (min p.1 t) ω)
      from funext fun ω ↦ by rw [simpleIto_apply]; rfl]
  refine Finset.measurable_sum _ (fun p hp ↦ ?_)
  by_cases ht : p.1 ≤ t
  · exact ((V.measurable_value p).mono (ℱ.mono ht) le_rfl).mul
      ((hB.measurable_le j (min_le_right p.2 t)).sub (hB.measurable_le j (min_le_right p.1 t)))
  · push Not at ht
    have h1 : min p.1 t = t := min_eq_right ht.le
    have h2 : min p.2 t = t := min_eq_right (ht.le.trans (V.le_of_mem_support_value p hp))
    simp only [h1, h2, sub_self, mul_zero]
    exact measurable_const

theorem memLp_value [IsProbabilityMeasure μ] (V : SimpleProcess ℝ ℱ) (p : ℝ≥0 × ℝ≥0) :
    MemLp (V.value p) 2 μ :=
  MemLp.of_bound ((V.measurable_value p).mono (ℱ.le p.1) le_rfl).aestronglyMeasurable
    V.valueBound (ae_of_all _ (V.value_le_valueBound p))

/-- The stopped integral is square-integrable. -/
theorem memLp_simpleIto [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (V : SimpleProcess ℝ ℱ) (t : ℝ≥0) : MemLp (simpleIto B j V t) 2 μ := by
  rw [show simpleIto B j V t = fun ω ↦ ∑ p ∈ V.value.support,
        V.value p ω * (B j (min p.2 t) ω - B j (min p.1 t) ω)
      from funext fun ω ↦ by rw [simpleIto_apply]; rfl]
  refine memLp_finsetSum _ fun p hp ↦ ?_
  by_cases ht : p.1 ≤ t
  · rw [min_eq_left ht]
    exact hB.memLp_mul_increment j (le_min (V.le_of_mem_support_value p hp) ht)
      (V.measurable_value p) (memLp_value V p)
  · push Not at ht
    have h1 : min p.1 t = t := min_eq_right ht.le
    have h2 : min p.2 t = t := min_eq_right (ht.le.trans (V.le_of_mem_support_value p hp))
    simp only [h1, h2, sub_self, mul_zero]
    exact memLp_const 0

omit mΩ in
private theorem clamped_increment_eq (X : ℝ≥0 → Ω → ℝ) {u v i k : ℝ≥0} (huv : u ≤ v)
    (hik : i ≤ k) (ω : Ω) :
    (X (min v k) ω - X (min u k) ω) - (X (min v i) ω - X (min u i) ω)
      = X (max (max u i) (min v k)) ω - X (max u i) ω := by
  rcases le_total i u with h1 | h1 <;> rcases le_total k u with h2 | h2 <;>
    rcases le_total i v with h3 | h3 <;> rcases le_total k v with h4 | h4 <;>
      simp_all <;> grind

/-- **The stopped elementary integral is a martingale** for the filtration carrying the sources. -/
theorem simpleIto_martingale [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (V : SimpleProcess ℝ ℱ) : Martingale (simpleIto B j V) ℱ μ := by
  refine ⟨fun t ↦ (simpleIto_measurable hB j V t).stronglyMeasurable, ?_⟩
  intro i k hik
  have hint : ∀ t : ℝ≥0, Integrable (simpleIto B j V t) μ :=
    fun t ↦ (memLp_simpleIto hB j V t).integrable (by norm_num)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (hint k)
    (fun s _ _ ↦ (hint i).integrableOn) (fun s hs _ ↦ ?_)
    (simpleIto_measurable hB j V i).stronglyMeasurable.aestronglyMeasurable
  have hpt : (fun ω ↦ simpleIto B j V i ω - simpleIto B j V k ω)
      = fun ω ↦ -∑ p ∈ V.value.support,
          V.value p ω * (B j (max (max p.1 i) (min p.2 k)) ω - B j (max p.1 i) ω) := by
    funext ω
    rw [simpleIto_apply, simpleIto_apply, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hcl := clamped_increment_eq (B j) (V.le_of_mem_support_value p hp) hik ω
    rw [← mul_sub, ← mul_neg]
    congr 1
    linarith [hcl]
  have hle : ∀ p : ℝ≥0 × ℝ≥0, max p.1 i ≤ max (max p.1 i) (min p.2 k) := fun _ ↦ le_max_left _ _
  have hterm : ∀ p ∈ V.value.support, Integrable (fun ω ↦ V.value p ω
      * (B j (max (max p.1 i) (min p.2 k)) ω - B j (max p.1 i) ω)) (μ.restrict s) :=
    fun p _ ↦ ((hB.memLp_mul_increment j (hle p)
      ((V.measurable_value p).mono (ℱ.mono (le_max_left _ _)) le_rfl)
      (memLp_value V p)).integrable (by norm_num)).integrableOn
  rw [← sub_eq_zero, ← integral_sub (hint i).integrableOn (hint k).integrableOn, hpt,
    integral_neg, neg_eq_zero, integral_finsetSum _ hterm]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hA : Measurable[ℱ (max p.1 i)] (s.indicator (V.value p)) :=
    ((V.measurable_value p).mono (ℱ.mono (le_max_left _ _)) le_rfl).indicator
      (ℱ.mono (le_max_right _ _) s hs)
  rw [← integral_indicator (ℱ.le i s hs),
    show (s.indicator fun ω ↦ V.value p ω
          * (B j (max (max p.1 i) (min p.2 k)) ω - B j (max p.1 i) ω))
        = fun ω ↦ s.indicator (V.value p) ω
          * (B j (max (max p.1 i) (min p.2 k)) ω - B j (max p.1 i) ω) from by
      funext ω; by_cases h : ω ∈ s <;> simp [h]]
  exact hB.integral_mul_increment j (hle p) hA

/-- **The pairing of two elementary integrals** ending by `T`, against sources `j` and `k`: the
double sum of the integrands' pairing for one source, `0` for two different sources. -/
theorem simpleIto_pairing [DecidableEq J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j k : J) {T : ℝ≥0} (V W : bdd ℱ T) :
    ∫ ω, simpleIto B j V.val T ω * simpleIto B k W.val T ω ∂μ
      = if j = k then ∑ p ∈ V.val.value.support, ∑ q ∈ W.val.value.support,
          (∫ ω, V.val.value p ω * W.val.value q ω ∂μ)
            * max 0 ((min (p.2 : ℝ) q.2) - max (p.1 : ℝ) q.1) else 0 := by
  set a : ℝ≥0 × ℝ≥0 → Ω → ℝ := fun p ω ↦ V.val.value p ω * (B j p.2 ω - B j p.1 ω)
  set b : ℝ≥0 × ℝ≥0 → Ω → ℝ := fun q ω ↦ W.val.value q ω * (B k q.2 ω - B k q.1 ω)
  have ha : ∀ p ∈ V.val.value.support, MemLp (a p) 2 μ := fun p hp ↦
    hB.memLp_mul_increment j (V.val.le_of_mem_support_value p hp) (V.val.measurable_value p)
      (memLp_value V.val p)
  have hb : ∀ q ∈ W.val.value.support, MemLp (b q) 2 μ := fun q hq ↦
    hB.memLp_mul_increment k (W.val.le_of_mem_support_value q hq) (W.val.measurable_value q)
      (memLp_value W.val q)
  have hint : ∀ p ∈ V.val.value.support, ∀ q ∈ W.val.value.support,
      Integrable (fun ω ↦ a p ω * b q ω) μ := fun p hp q hq ↦ (ha p hp).integrable_mul (hb q hq)
  calc ∫ ω, simpleIto B j V.val T ω * simpleIto B k W.val T ω ∂μ
      = ∫ ω, ∑ p ∈ V.val.value.support, ∑ q ∈ W.val.value.support, a p ω * b q ω ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        change simpleIto B j V.val T ω * simpleIto B k W.val T ω = _
        rw [simpleIto_of_le j V.val V.property, simpleIto_of_le k W.val W.property, Finsupp.sum,
          Finsupp.sum, Finset.sum_mul_sum]
    _ = ∑ p ∈ V.val.value.support, ∑ q ∈ W.val.value.support, ∫ ω, a p ω * b q ω ∂μ := by
        rw [integral_finsetSum _ fun p hp ↦ integrable_finsetSum _ fun q hq ↦ hint p hp q hq]
        exact Finset.sum_congr rfl fun p hp ↦ integral_finsetSum _ fun q hq ↦ hint p hp q hq
    _ = ∑ p ∈ V.val.value.support, ∑ q ∈ W.val.value.support,
          (if j = k then (∫ ω, V.val.value p ω * W.val.value q ω ∂μ)
            * max 0 ((min (p.2 : ℝ) q.2) - max (p.1 : ℝ) q.1) else 0) := by
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
        exact hB.rect_pairing j k (V.val.measurable_value p) (W.val.measurable_value q)
          (fun ω ↦ by rw [← Real.norm_eq_abs]; exact V.val.value_le_valueBound p ω)
          (fun ω ↦ by rw [← Real.norm_eq_abs]; exact W.val.value_le_valueBound q ω)
          (V.val.le_of_mem_support_value p hp) (W.val.le_of_mem_support_value q hq)
    _ = _ := by
        split_ifs <;> simp

/-! ### The integral against one source, and its isometry -/

/-- The stopped elementary integral against source `j`, as a linear map into `L²(μ)` on the
simple processes ending by `T`. -/
def stoppedLM [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J) (T t : ℝ≥0) :
    bdd ℱ T →ₗ[ℝ] Lp ℝ 2 μ where
  toFun V := (memLp_simpleIto hB j V.val t).toLp _
  map_add' V W := by
    change (memLp_simpleIto hB j ((V + W) : bdd ℱ T).val t).toLp _ = _
    rw [Submodule.coe_add, ← MemLp.toLp_add (memLp_simpleIto hB j V.val t)
      (memLp_simpleIto hB j W.val t)]
    congr 1
    exact simpleIto_add j V.val W.val t
  map_smul' c V := by
    change (memLp_simpleIto hB j ((c • V) : bdd ℱ T).val t).toLp _ = _
    rw [Submodule.coe_smul, RingHom.id_apply,
      ← MemLp.toLp_const_smul c (memLp_simpleIto hB j V.val t)]
    congr 1
    exact simpleIto_smul j c V.val t

theorem coeFn_stoppedLM [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t : ℝ≥0) (V : bdd ℱ T) : ⇑(stoppedLM hB j T t V) =ᵐ[μ] simpleIto B j V.val t :=
  (memLp_simpleIto hB j V.val t).coeFn_toLp

/-- The pairing of two stopped integrals at the horizon, as elements of `L²(μ)`. -/
theorem stoppedLM_inner [DecidableEq J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j k : J) (T : ℝ≥0) (V W : bdd ℱ T) :
    ⟪stoppedLM hB j T T V, stoppedLM hB k T T W⟫_ℝ
      = if j = k then ⟪emb μ T V, emb μ T W⟫_ℝ else 0 := by
  rw [L2.inner_def, emb_inner]
  rw [← simpleIto_pairing hB j k V W]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stoppedLM hB j T T V, coeFn_stoppedLM hB k T T W] with ω hV hW
  rw [hV, hW, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
  simp only [RCLike.re_to_real]
  ring

/-- At the horizon the stopped integral has the norm of its integrand. -/
theorem norm_stoppedLM_horizon [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (V : bdd ℱ T) : ‖stoppedLM hB j T T V‖ = ‖emb μ T V‖ := by
  classical
  have h := stoppedLM_inner hB j j T V V
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- **The contraction**: the integral stopped at any time has at most the norm of its integrand.
Before the horizon the stopped integral is the conditional expectation of the integral at the
horizon (the martingale), and conditional expectation does not increase the `L²` norm. -/
theorem norm_stoppedLM_le [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t : ℝ≥0) (V : bdd ℱ T) : ‖stoppedLM hB j T t V‖ ≤ ‖emb μ T V‖ := by
  rw [← norm_stoppedLM_horizon hB j T V]
  have hT' : simpleIto B j V.val (max t T) = simpleIto B j V.val T := by
    funext ω
    rw [simpleIto_of_le j V.val (fun p hp ↦ (V.property p hp).trans (le_max_right t T)),
      simpleIto_of_le j V.val V.property]
  have hcond : μ[simpleIto B j V.val T | ℱ t] =ᵐ[μ] simpleIto B j V.val t := by
    have := (simpleIto_martingale hB j V.val).2 t (max t T) (le_max_left t T)
    rwa [hT'] at this
  simp only [stoppedLM, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp]
  refine ENNReal.toReal_mono (memLp_simpleIto hB j V.val T).eLpNorm_lt_top.ne ?_
  calc eLpNorm (simpleIto B j V.val t) 2 μ
      = eLpNorm (μ[simpleIto B j V.val T | ℱ t]) 2 μ := (eLpNorm_congr_ae hcond).symm
    _ ≤ eLpNorm (simpleIto B j V.val T) 2 μ := eLpNorm_condExp_le_eLpNorm _ (by simp)

/-- **The integral against source `j` stopped at time `t`**, of a predictable integrand in
`L²(dt ⊗ P)` on `[0,T]`: the extension of the stopped elementary integral. -/
def itoAt [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J) (T t : ℝ≥0) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 μ :=
  (stoppedLM hB j T t).extendOfNorm (emb μ T)

/-- **The integral against source `j` on `[0,T]`**: `itoAt` at the horizon. -/
def ito [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 μ :=
  itoAt hB j T T

/-- On a simple integrand the integral is the stopped elementary integral. -/
theorem itoAt_emb [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J) (T t : ℝ≥0)
    (V : bdd ℱ T) : itoAt hB j T t (emb μ T V) = stoppedLM hB j T t V :=
  LinearMap.extendOfNorm_eq (emb_denseRange T)
    ⟨1, fun W ↦ by rw [one_mul]; exact norm_stoppedLM_le hB j T t W⟩ V

/-- The stopped integral has at most the norm of its integrand. -/
theorem norm_itoAt_le [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) : ‖itoAt hB j T t f‖ ≤ ‖f‖ := by
  have h := LinearMap.norm_extendOfNorm_apply_le (f := stoppedLM hB j T t) (emb_denseRange T) 1
    (fun W ↦ by rw [one_mul]; exact norm_stoppedLM_le hB j T t W) f
  rw [one_mul] at h
  exact h

/-- **The polarized isometry with the cross terms**: on one filtration carrying the sources, the
integrals of `f` against source `j` and of `g` against source `k` pair as `⟪f, g⟫` for one source
and as `0` for two different sources. -/
theorem ito_inner [DecidableEq J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (j k : J) (T : ℝ≥0) (f g : Lp ℝ 2 (predMeasure ℱ μ T)) :
    ⟪ito hB j T f, ito hB k T g⟫_ℝ = if j = k then ⟪f, g⟫_ℝ else 0 := by
  refine (emb_denseRange (ℱ := ℱ) (μ := μ) T).induction_on₂
    (p := fun f g ↦ ⟪ito hB j T f, ito hB k T g⟫_ℝ = if j = k then ⟪f, g⟫_ℝ else 0) ?_ ?_ f g
  · refine isClosed_eq ?_ ?_
    · exact ((ito hB j T).continuous.comp continuous_fst).inner
        ((ito hB k T).continuous.comp continuous_snd)
    · split_ifs
      · exact continuous_fst.inner continuous_snd
      · exact continuous_const
  · intro V W
    simp only [ito, itoAt_emb]
    exact stoppedLM_inner hB j k T V W

/-- **The Itô isometry** against each source. -/
theorem ito_norm [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J) (T : ℝ≥0)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) : ‖ito hB j T f‖ = ‖f‖ := by
  classical
  have h := ito_inner hB j j T f f
  rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- **The vector integral** `Σⱼ ∫ fⱼ dBʲ` over finitely many sources. -/
def itoVec [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) : Lp ℝ 2 μ :=
  ∑ j, ito hB j T (f j)

/-- **The isometry of the vector integral**: its squared norm is the sum of the integrands'
squared norms; the cross terms of different sources vanish. -/
theorem itoVec_norm_sq [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ‖itoVec hB T f‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
  classical
  rw [itoVec, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [ito_inner, ite_eq_left rfl, real_inner_self_eq_norm_sq]
  · intro k _ hkj
    rw [ito_inner, ite_eq_right (Ne.symm hkj)]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-! ### The test: an integrand reading two sources and the start -/

/-- The elementary integrand `Z · 1_{(a,b]}`, `Z` known at `a` and bounded, as a simple process
ending by `T`. -/
def elementary {T a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (Z : Ω → ℝ) (hZ : Measurable[ℱ a] Z)
    {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) : bdd ℱ T :=
  ⟨{ valueBot := 0
     value := Finsupp.single (a, b) Z
     le_of_mem_support_value := fun p hp ↦ by
       rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hp)]
       exact hab
     measurable_valueBot := measurable_const
     measurable_value' := fun p hp ↦ by
       rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hp), Finsupp.single_eq_same]
       exact hZ
     bounded_valueBot := ⟨0, by simp⟩
     bounded_value := ⟨C, fun p hp ω ↦ by
       rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hp), Finsupp.single_eq_same,
         Real.norm_eq_abs]
       exact hC ω⟩ },
   fun p hp ↦ by
     rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hp)]
     exact hbT⟩

/-- **The test.** On one filtration carrying two different sources `j₁ ≠ j₂`, take a start `x₀`
known at time `0` and a bounded measurable `σ`, and the integrand
`φ(t, ω) = 1_{(a,b]}(t) · σ(B^{j₁}_a(ω), B^{j₂}_a(ω), x₀(ω))`, which reads both sources and the
start. Then `φ` is in the integrand space (its class is that function), its integral against each
source `k` is `σ(…) · (Bᵏ_b − Bᵏ_a)`, and the vector integral against the two sources has squared
norm `2 (b - a) E[σ(…)²]`: the two isometries add and the cross term vanishes. -/
theorem two_sources_and_start [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {j₁ j₂ : J} (h12 : j₁ ≠ j₂) {x₀ : Ω → ℝ}
    (hx₀ : Measurable[ℱ 0] x₀) {σ : ℝ × ℝ × ℝ → ℝ} (hσ : Measurable σ) {C : ℝ}
    (hC : ∀ x, |σ x| ≤ C) {a b T : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) :
    ∃ φ : Lp ℝ 2 (predMeasure ℱ μ T),
      (φ : ℝ≥0 × Ω → ℝ) =ᵐ[predMeasure ℱ μ T]
        (fun z ↦ (Set.Ioc a b).indicator (fun _ ↦ (1 : ℝ)) z.1
          * σ (B j₁ a z.2, B j₂ a z.2, x₀ z.2)) ∧
      (∀ k, (ito hB k T φ : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ σ (B j₁ a ω, B j₂ a ω, x₀ ω) * (B k b ω - B k a ω)) ∧
      ‖ito hB j₁ T φ + ito hB j₂ T φ‖ ^ 2
        = 2 * (((b : ℝ) - a) * ∫ ω, σ (B j₁ a ω, B j₂ a ω, x₀ ω) ^ 2 ∂μ) := by
  classical
  set Z : Ω → ℝ := fun ω ↦ σ (B j₁ a ω, B j₂ a ω, x₀ ω)
  have hZ : Measurable[ℱ a] Z :=
    hσ.comp ((hB.measurable_le j₁ le_rfl).prodMk
      ((hB.measurable_le j₂ le_rfl).prodMk (hx₀.mono (ℱ.mono bot_le) le_rfl)))
  set V := elementary hab hbT Z hZ (fun ω ↦ hC _)
  refine ⟨emb μ T V, ?_, fun k ↦ ?_, ?_⟩
  · filter_upwards [coeFn_emb T V] with z hz
    rw [hz]
    by_cases h0 : z.1 = 0
    · have hz1 : z.1 ∉ Set.Ioc a b := fun h ↦ (h0 ▸ h.1).not_ge bot_le
      change ⇑V.val z.1 z.2 = _
      rw [SimpleProcess.apply_eq, Set.indicator_of_notMem hz1, zero_mul]
      simp [V, elementary, h0]
    · rw [uncurry_eq_sum_bands V.val h0]
      have hsupp : V.val.value.support ⊆ {(a, b)} := Finsupp.support_single_subset
      rw [Finset.sum_subset hsupp (fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp]
        simp [MathFin.ItoIntegralL2.elemIntegrand]), Finset.sum_singleton]
      simp [MathFin.ItoIntegralL2.elemIntegrand, V, elementary, Z]
  · rw [show ito hB k T (emb μ T V) = stoppedLM hB k T T V from itoAt_emb hB k T T V]
    filter_upwards [coeFn_stoppedLM hB k T T V] with ω hω
    rw [hω, simpleIto_of_le k V.val V.property, Finsupp.sum]
    have hsupp : V.val.value.support ⊆ {(a, b)} := Finsupp.support_single_subset
    rw [Finset.sum_subset hsupp (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp]; simp),
      Finset.sum_singleton]
    simp [V, elementary, Z]
  · have hφ : ‖emb μ T V‖ ^ 2 = ((b : ℝ) - a) * ∫ ω, Z ω ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, emb_inner]
      have hsupp : V.val.value.support ⊆ {(a, b)} := Finsupp.support_single_subset
      rw [Finset.sum_subset hsupp (fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp]; simp), Finset.sum_singleton,
        Finset.sum_subset hsupp (fun p _ hp ↦ by
        rw [Finsupp.notMem_support_iff.mp hp]; simp), Finset.sum_singleton]
      simp only [V, elementary, Finsupp.single_eq_same, min_self, max_self]
      rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast hab)), mul_comm]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [sq])
    rw [norm_add_sq_real, ito_inner, ite_eq_right h12, ito_norm, ito_norm, hφ]
    ring

end ItoFiltration
end
end MindFormal
