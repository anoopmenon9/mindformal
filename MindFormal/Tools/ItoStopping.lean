import MindFormal.Tools.ItoMartingale
import BrownianMotion.StochasticIntegral.Predictable
set_option linter.style.header false

/-!
The integral of `ItoFiltration` stopped at a stopping time. For a stopping time `τ` of the
filtration carrying the sources, the continuous version of `∫ f dBʲ` read at `t ∧ τ` is almost
surely the continuous version of `∫ 1{s ≤ τ} f dBʲ` read at `t`: an integral started or stopped at a
stopping time is an integral from `0` of an integrand cut by the stopping time. The route: an
integrand switched on after a time `a` on an event `F` known at `a` integrates to `1_F` times the
increment of the integral after `a` (checked on the predictable rectangles, which determine a
continuous linear map); the stochastic interval `[0, τ]` is approximated from above on the grids of
`[0,T]` with `n + 1` steps, on which the cut integral telescopes to the integral read at the grid
time following `τ`; and the limit is taken in `L²` on one side and along the continuous paths on
the other.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace

/-! ### Multiplying an `L²` function by the indicator of a set -/

section Indicator

variable {α : Type*} {m : MeasurableSpace α} {ν : Measure α}

/-- Multiplication by the indicator of a measurable set, as a continuous linear map on `L²`. -/
def indicatorCLM (S : Set α) (hS : MeasurableSet S) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hS).toLp _
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (f + g)).indicator hS).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).indicator hS).toLp _) (((Lp.memLp g).indicator hS).toLp _),
          ((Lp.memLp f).indicator hS).coeFn_toLp, ((Lp.memLp g).indicator hS).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases h : x ∈ S
        · simp only [Set.indicator_of_mem h]; exact h5
        · simp only [Set.indicator_of_notMem h, add_zero]
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [((Lp.memLp (c • f)).indicator hS).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp f).indicator hS).toLp _),
          ((Lp.memLp f).indicator hS).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        by_cases h : x ∈ S
        · simp only [Set.indicator_of_mem h]; exact h4
        · simp only [Set.indicator_of_notMem h, smul_zero] }
    1 (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, one_mul]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_indicator_le _ hS))

theorem coeFn_indicatorCLM (S : Set α) (hS : MeasurableSet S) (f : Lp ℝ 2 ν) :
    ⇑(indicatorCLM S hS f) =ᵐ[ν] S.indicator ⇑f :=
  ((Lp.memLp f).indicator hS).coeFn_toLp

/-- Multiplying by the indicators of sets whose memberships eventually agree with those of `S'`,
almost everywhere, converges in `L²` to multiplying by the indicator of `S'`. -/
theorem tendsto_indicatorCLM {S : ℕ → Set α} {S' : Set α} (hS : ∀ n, MeasurableSet (S n))
    (hS' : MeasurableSet S') (h : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, (x ∈ S n ↔ x ∈ S')) (f : Lp ℝ 2 ν) :
    Tendsto (fun n ↦ indicatorCLM (S n) (hS n) f) atTop (𝓝 (indicatorCLM S' hS' f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ n, ‖indicatorCLM (S n) (hS n) f - indicatorCLM S' hS' f‖
      = Real.sqrt (∫ x, ((S n).indicator f x - S'.indicator f x) ^ 2 ∂ν) := by
    intro n
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (indicatorCLM (S n) (hS n) f) (indicatorCLM S' hS' f),
      coeFn_indicatorCLM (S n) (hS n) f, coeFn_indicatorCLM S' hS' f] with x h1 h2 h3
    rw [real_inner_self_eq_norm_sq, h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, sq_abs]
  simp_rw [hsq]
  rw [← Real.sqrt_zero]
  refine Tendsto.sqrt ?_
  have hd := tendsto_integral_of_dominated_convergence (fun x ↦ (f x) ^ 2)
    (F := fun n x ↦ ((S n).indicator f x - S'.indicator f x) ^ 2) (f := fun _ ↦ (0 : ℝ))
    (fun n ↦ ((((Lp.aestronglyMeasurable f).indicator (hS n)).sub
      ((Lp.aestronglyMeasurable f).indicator hS')).pow 2))
    (Lp.memLp f).integrable_sq
    (fun n ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases h1 : x ∈ S n <;> by_cases h2 : x ∈ S' <;>
        simp only [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, not_false_eq_true,
          sub_self, sub_zero, zero_sub, neg_sq, le_refl, ne_eq, OfNat.ofNat_ne_zero, zero_pow] <;>
        positivity)
    (by
      filter_upwards [h] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with n hn
      by_cases h2 : x ∈ S' <;> simp [h2, hn])
  simpa using hd

end Indicator

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-! ### A continuous linear map on the integrand space is fixed by the rectangles -/

/-- An integrand orthogonal to every predictable rectangle ending by `T` is zero. -/
theorem eq_zero_of_inner_rect [IsFiniteMeasure μ] {T : ℝ≥0} (g : Lp ℝ 2 (predMeasure ℱ μ T))
    (h : ∀ (a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) (F : Set Ω) (hF : MeasurableSet[ℱ a] F),
      ⟪emb μ T (rect hab hbT hF), g⟫_ℝ = 0) : g = 0 := by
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
        exact h a (min b T) hab' (min_le_right _ _) F hF
      · push Not at hab'
        rw [Set.Ioc_eq_empty (not_lt.mpr hab'.le), Set.empty_prod, setIntegral_empty]
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  refine (Lp.eq_zero_iff_ae_eq_zero (f := g)).mpr ?_
  exact Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (fun _ _ _ ↦ ((Lp.memLp g).integrable one_le_two).integrableOn)
    (fun s hs _ ↦ setIntegral_eq_zero_of_rect T ((Lp.memLp g).integrable one_le_two) h_orth s hs)

/-- **Two continuous linear maps on the integrand space that agree on every predictable rectangle
ending by `T` are equal.** -/
theorem clm_ext_rect [IsFiniteMeasure μ] {T : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L₁ L₂ : Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] E)
    (h : ∀ (a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) (F : Set Ω) (hF : MeasurableSet[ℱ a] F),
      L₁ (emb μ T (rect hab hbT hF)) = L₂ (emb μ T (rect hab hbT hF))) : L₁ = L₂ := by
  set K := (L₁ - L₂).ker
  have hK : IsClosed (K : Set (Lp ℝ 2 (predMeasure ℱ μ T))) :=
    ContinuousLinearMap.isClosed_ker (L₁ - L₂)
  have : CompleteSpace K := hK.completeSpace_coe
  have hperp : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    refine eq_zero_of_inner_rect g fun a b hab hbT F hF ↦ ?_
    refine (Submodule.mem_orthogonal K g).mp hg _ ?_
    simp [K, h a b hab hbT F hF]
  have htop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hperp
  ext f
  have hf : f ∈ K := htop ▸ Submodule.mem_top
  simpa [K, sub_eq_zero] using hf

/-! ### The integral of an integrand switched on after a time, on an event known at it -/

/-- The integral of the predictable rectangle `(a,b] × F`, stopped at `t`, is `1_F` times the
source's increment over `(a ∧ t, b ∧ t]`. -/
theorem itoAt_rect [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J) {T a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) (t : ℝ≥0) :
    (itoAt hB j T t (emb μ T (rect hab hbT hF)) : Ω → ℝ) =ᵐ[μ]
      F.indicator (fun ω ↦ B j (min b t) ω - B j (min a t) ω) := by
  rw [itoAt_emb]
  filter_upwards [coeFn_stoppedLM hB j T t (rect hab hbT hF)] with ω hω
  rw [hω]
  change SimpleProcess.integral (ContinuousLinearMap.mul ℝ ℝ)
    ((ElementaryPredictableSet.IocProd a b hF).indicator (1 : ℝ)) (B j) t ω = _
  have e : ∀ x y : ℝ≥0, (min (x : WithTop ℝ≥0) y).untopA = min x y := fun x y ↦ by
    rw [← WithTop.coe_min]; rfl
  rw [ElementaryPredictableSet.integral_indicator_apply]
  simp only [ElementaryPredictableSet.IocProd, hab, ↓reduceIte, Finset.sum_singleton,
    stoppedProcess, ContinuousLinearMap.mul_apply', one_mul, e]

/-- An integrand times the indicator of a predictable set. -/
abbrev restrictPred {T : ℝ≥0} (S : Set (ℝ≥0 × Ω)) (hS : MeasurableSet[ℱ.predictable] S) :
    Lp ℝ 2 (predMeasure ℱ μ T) →L[ℝ] Lp ℝ 2 (predMeasure ℱ μ T) :=
  indicatorCLM S hS

omit mΩ in
/-- The increments of a path stopped at `t` and at `t ∧ a`, over `(c,d]`: their difference is the
increment over `(a ∨ c, d]` stopped at `t` when that interval is not empty, and `0` otherwise. -/
theorem increment_identity (X : ℝ≥0 → ℝ) {a c d t : ℝ≥0} (hcd : c ≤ d) :
    (X (min d t) - X (min c t)) - (X (min d (min t a)) - X (min c (min t a)))
      = if max a c ≤ d then X (min d t) - X (min (max a c) t) else 0 := by
  rcases le_total a c with hac | hca
  · rw [max_eq_right hac, ite_eq_left hcd,
      min_eq_right ((min_le_right t a).trans (hac.trans hcd)),
      min_eq_right ((min_le_right t a).trans hac)]
    ring
  · have h2 : min c (min t a) = min c t :=
      le_antisymm (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
        (le_min (min_le_left _ _) (le_min (min_le_right _ _) ((min_le_left _ _).trans hca)))
    rw [max_eq_left hca, h2]
    by_cases had : a ≤ d
    · rw [ite_eq_left had, min_eq_right ((min_le_right t a).trans had), min_comm t a]
      ring
    · push Not at had
      rw [ite_eq_right (not_le.mpr had), min_comm t a, ← min_assoc, min_eq_left had.le]
      ring

/-- **An integrand switched on after `a`, on an event `F` known at `a`**: the integral stopped at
`t` of `f` restricted to `(a, ∞) × F` is `1_F` times the increment of the integral of `f` from
`t ∧ a` to `t`. -/
theorem itoAt_restrict_Ioi [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t a : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[ℱ a] F) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoAt hB j T t (restrictPred (Set.Ioi a ×ˢ F) (measurableSet_predictable_Ioi_prod hF) f)
      = indicatorCLM F (ℱ.le a F hF) (itoAt hB j T t f - itoAt hB j T (min t a) f) := by
  classical
  have key := clm_ext_rect
    ((itoAt hB j T t).comp (restrictPred (Set.Ioi a ×ˢ F) (measurableSet_predictable_Ioi_prod hF)))
    ((indicatorCLM F (ℱ.le a F hF)).comp (itoAt hB j T t - itoAt hB j T (min t a))) ?_
  · exact DFunLike.congr_fun key f
  intro c d hcd hdT G hG
  simp only [ContinuousLinearMap.comp_apply, sub_apply]
  have hRHS : (indicatorCLM F (ℱ.le a F hF) (itoAt hB j T t (emb μ T (rect hcd hdT hG))
      - itoAt hB j T (min t a) (emb μ T (rect hcd hdT hG))) : Ω → ℝ) =ᵐ[μ]
      F.indicator (G.indicator fun ω ↦ if max a c ≤ d then
        B j (min d t) ω - B j (min (max a c) t) ω else 0) := by
    filter_upwards [coeFn_indicatorCLM F (ℱ.le a F hF) (itoAt hB j T t (emb μ T (rect hcd hdT hG))
        - itoAt hB j T (min t a) (emb μ T (rect hcd hdT hG))),
      Lp.coeFn_sub (itoAt hB j T t (emb μ T (rect hcd hdT hG)))
        (itoAt hB j T (min t a) (emb μ T (rect hcd hdT hG))),
      itoAt_rect hB j hcd hdT hG t, itoAt_rect hB j hcd hdT hG (min t a)] with ω h1 h2 h3 h4
    rw [h1]
    by_cases hωF : ω ∈ F
    · rw [Set.indicator_of_mem hωF, Set.indicator_of_mem hωF, h2, Pi.sub_apply, h3, h4]
      by_cases hωG : ω ∈ G
      · rw [Set.indicator_of_mem hωG, Set.indicator_of_mem hωG, Set.indicator_of_mem hωG]
        exact increment_identity (fun s ↦ B j s ω) hcd
      · simp [Set.indicator_of_notMem hωG]
    · simp [Set.indicator_of_notMem hωF]
  by_cases hacd : max a c ≤ d
  · have hFG : MeasurableSet[ℱ (max a c)] (F ∩ G) :=
      (ℱ.mono (le_max_left a c) F hF).inter (ℱ.mono (le_max_right a c) G hG)
    have hr : restrictPred (Set.Ioi a ×ˢ F) (measurableSet_predictable_Ioi_prod hF)
        (emb μ T (rect hcd hdT hG)) = emb μ T (rect hacd hdT hFG) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_indicatorCLM _ (measurableSet_predictable_Ioi_prod hF)
          (emb μ T (rect hcd hdT hG)), coeFn_emb T (rect hcd hdT hG),
        coeFn_emb T (rect hacd hdT hFG)] with z h1 h2 h3
      rw [h1, h3, Set.indicator_apply, h2, uncurry_rect, uncurry_rect]
      obtain ⟨s, ω⟩ := z
      by_cases h₁ : a < s <;> by_cases h₂ : c < s <;> by_cases h₃ : s ≤ d <;>
        by_cases h₄ : ω ∈ F <;> by_cases h₅ : ω ∈ G <;>
        simp [h₁, h₂, h₃, h₄, h₅]
    rw [hr]
    refine Lp.ext ((itoAt_rect hB j hacd hdT hFG t).trans (hRHS.trans ?_).symm)
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [ite_eq_left hacd]
    by_cases h₄ : ω ∈ F <;> by_cases h₅ : ω ∈ G <;> simp [h₄, h₅]
  · have hr : restrictPred (Set.Ioi a ×ˢ F) (measurableSet_predictable_Ioi_prod hF)
        (emb μ T (rect hcd hdT hG)) = 0 := by
      refine Lp.ext ?_
      filter_upwards [coeFn_indicatorCLM _ (measurableSet_predictable_Ioi_prod hF)
          (emb μ T (rect hcd hdT hG)), coeFn_emb T (rect hcd hdT hG),
        Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ T)] with z h1 h2 h3
      rw [h1, h3, Set.indicator_apply, h2, uncurry_rect]
      obtain ⟨s, ω⟩ := z
      push Not at hacd
      split_ifs with hmem
      · refine (Set.indicator_of_notMem ?_ _).trans rfl
        rintro ⟨⟨hcs, hsd⟩, -⟩
        exact absurd (lt_of_lt_of_le (max_lt hmem.1 hcs) hsd) (not_lt.mpr hacd.le)
      · rfl
    rw [hr, map_zero]
    refine Lp.ext (hRHS.trans ?_).symm
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω h0
    rw [h0]
    simp only [hacd, ↓reduceIte, Set.indicator_zero, Pi.zero_apply]

/-- **An integrand switched on over `(a,b]`, on an event `G` known at `a`**: the integral stopped at
`t` is `1_G` times the increment of the integral of `f` from `t ∧ a` to `t ∧ b`. -/
theorem itoAt_restrict_Ioc [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T t : ℝ≥0) {a b : ℝ≥0} (hab : a ≤ b) {G : Set Ω} (hG : MeasurableSet[ℱ a] G)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoAt hB j T t (restrictPred (Set.Ioc a b ×ˢ G) (measurableSet_predictable_Ioc_prod a b hG) f)
      = indicatorCLM G (ℱ.le a G hG) (itoAt hB j T (min t b) f - itoAt hB j T (min t a) f) := by
  classical
  have hGb : MeasurableSet[ℱ b] G := ℱ.mono hab G hG
  have hsplit : restrictPred (Set.Ioc a b ×ˢ G) (measurableSet_predictable_Ioc_prod a b hG) f
      = restrictPred (Set.Ioi a ×ˢ G) (measurableSet_predictable_Ioi_prod hG) f
        - restrictPred (Set.Ioi b ×ˢ G) (measurableSet_predictable_Ioi_prod hGb) f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_indicatorCLM _ (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) a b hG) f,
      coeFn_indicatorCLM _ (measurableSet_predictable_Ioi_prod hG) f,
      coeFn_indicatorCLM _ (measurableSet_predictable_Ioi_prod hGb) f,
      Lp.coeFn_sub (restrictPred (Set.Ioi a ×ˢ G) (measurableSet_predictable_Ioi_prod hG) f)
        (restrictPred (Set.Ioi b ×ˢ G) (measurableSet_predictable_Ioi_prod hGb) f)]
      with z h1 h2 h3 h4
    have hset : Set.Ioc a b ×ˢ G = (Set.Ioi a ×ˢ G) \ (Set.Ioi b ×ˢ G) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi, Set.mem_sdiff, not_and]
      constructor
      · intro h
        exact ⟨⟨h.1.1, h.2⟩, fun hbs _ ↦ absurd hbs (not_lt.mpr h.1.2)⟩
      · intro h
        exact ⟨⟨h.1.1, not_lt.mp fun hbs ↦ h.2 hbs h.1.2⟩, h.1.2⟩
    have hsub : Set.Ioi b ×ˢ G ⊆ Set.Ioi a ×ˢ G := Set.prod_mono (Set.Ioi_subset_Ioi hab) le_rfl
    rw [h1, h4, Pi.sub_apply, h2, h3, hset, Set.indicator_sdiff hsub]
    rfl
  have hG' : MeasurableSet G := ℱ.le a G hG
  rw [hsplit, map_sub, itoAt_restrict_Ioi hB j T t a hG, itoAt_restrict_Ioi hB j T t b hGb,
    ← map_sub]
  congr 1
  abel

/-! ### The stochastic interval of a stopping time, and its approximation on a grid -/

/-- The stochastic interval `[0, τ]`: the pairs `(s, ω)` with `s ≤ τ ω`. -/
def stopSet (τ : Ω → WithTop ℝ≥0) : Set (ℝ≥0 × Ω) := {z | (z.1 : WithTop ℝ≥0) ≤ τ z.2}

/-- The stochastic interval of a stopping time is predictable: its indicator is adapted and
left-continuous. -/
theorem measurableSet_stopSet {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.predictable] (stopSet τ) := by
  let g : ℝ≥0 → Ω → ℝ := fun t ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator fun _ ↦ 1
  have hg : IsStronglyPredictable ℱ g := by
    refine StronglyAdapted.isStronglyPredictable_of_leftContinuous (fun t ↦ ?_) fun ω a ↦ ?_
    · exact stronglyMeasurable_const.indicator (hτ.measurableSet_ge t)
    · exact continuousWithinAt_indicator_coe_le (τ ω) (1 : ℝ) a
  have h_eq : stopSet τ = Function.uncurry g ⁻¹' {1} := by
    ext ⟨t, ω⟩
    simp [stopSet, g]
  rw [h_eq]
  exact hg.measurable (measurableSet_singleton 1)

/-- Grid time `k` of `[0,T]` cut into `n + 1` steps. -/
def gridTime (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := k * (T / (n + 1))

/-- The grid's event that `τ` comes after grid time `k`. -/
def gridEvent (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (n k : ℕ) : Set Ω :=
  {ω | (gridTime T n k : WithTop ℝ≥0) < τ ω}

theorem measurableSet_gridEvent {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0)
    (n k : ℕ) : MeasurableSet[ℱ (gridTime T n k)] (gridEvent T τ n k) :=
  hτ.measurableSet_gt _

theorem gridTime_mono (T : ℝ≥0) (n : ℕ) : Monotone (gridTime T n) := fun _ _ hkl ↦
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) zero_le

/-- The grid's rectangle `(tₖ, tₖ₊₁] × {tₖ < τ}`. -/
def gridRect (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (n k : ℕ) : Set (ℝ≥0 × Ω) :=
  Set.Ioc (gridTime T n k) (gridTime T n (k + 1)) ×ˢ gridEvent T τ n k

theorem measurableSet_gridRect {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0)
    (n k : ℕ) : MeasurableSet[ℱ.predictable] (gridRect T τ n k) :=
  measurableSet_predictable_Ioc_prod _ _ (measurableSet_gridEvent hτ T n k)

/-- The approximation of `[0, τ]` on the grid: the union of the grid's rectangles, `k ≤ n`. -/
def stopGrid (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (n : ℕ) : Set (ℝ≥0 × Ω) :=
  ⋃ k ∈ Finset.range (n + 1), gridRect T τ n k

theorem measurableSet_stopGrid {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) (n : ℕ) :
    MeasurableSet[ℱ.predictable] (stopGrid T τ n) :=
  Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_gridRect hτ T n k

omit mΩ in
/-- On `(0,T] × Ω`, membership of the grid approximation eventually agrees with membership of the
stochastic interval. -/
theorem eventually_mem_stopGrid_iff (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) {s : ℝ≥0} (hs0 : 0 < s)
    (hsT : s ≤ T) (ω : Ω) :
    ∀ᶠ n in atTop, ((s, ω) ∈ stopGrid T τ n ↔ (s, ω) ∈ stopSet τ) := by
  have hT : 0 < T := hs0.trans_le hsT
  have hmem : ∀ n, (s, ω) ∈ stopGrid T τ n ↔ ∃ k, gridTime T n k < s ∧
      s ≤ gridTime T n (k + 1) ∧ k ≤ n ∧ (gridTime T n k : WithTop ℝ≥0) < τ ω := by
    intro n
    simp [stopGrid, gridRect, gridEvent, and_assoc]
  by_cases hτs : (s : WithTop ℝ≥0) ≤ τ ω
  · refine Eventually.of_forall fun n ↦ ?_
    simp only [hmem, stopSet, Set.mem_ofPred_eq, hτs, iff_true]
    set h : ℝ≥0 := T / (n + 1)
    have hh : 0 < h := div_pos hT (by positivity)
    set k := ⌈s / h⌉₊
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hs0 hh)).ne'
    have hkn : k ≤ n + 1 := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ hh]
      calc s ≤ T := hsT
        _ = (((n + 1 : ℕ) : ℝ≥0)) * h := by
          simp only [h, Nat.cast_add, Nat.cast_one]
          rw [mul_div_cancel₀ _ (by positivity)]
    have hlt : ((k - 1 : ℕ) : ℝ≥0) < s / h := by
      have h1 : ((k - 1 : ℕ) : ℝ≥0) + 1 = (k : ℝ≥0) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hk1]
      have h2 : (k : ℝ≥0) < s / h + 1 := Nat.ceil_lt_add_one zero_le
      rw [← h1] at h2
      exact (add_lt_add_iff_right 1).mp h2
    refine ⟨k - 1, ?_, ?_, by omega, ?_⟩
    · simpa [gridTime, h, lt_div_iff₀ hh] using hlt
    · have hle : s / h ≤ ((k - 1 + 1 : ℕ) : ℝ≥0) := by
        rw [Nat.sub_add_cancel hk1]; exact Nat.le_ceil _
      simpa [gridTime, h, div_le_iff₀ hh] using hle
    · refine lt_of_lt_of_le ?_ hτs
      have : gridTime T n (k - 1) < s := by simpa [gridTime, h, lt_div_iff₀ hh] using hlt
      exact_mod_cast this
  · push Not at hτs
    obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, τ ω = r := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hτs) |>.imp
      fun _ h ↦ h.symm
    rw [hr] at hτs
    have hrs : r < s := WithTop.coe_lt_coe.mp hτs
    have htend : Tendsto (fun n : ℕ ↦ T / (n + 1)) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      have := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    filter_upwards [htend.eventually_lt_const (tsub_pos_of_lt hrs)] with n hn
    simp only [hmem, stopSet, Set.mem_ofPred_eq, hr, iff_false, not_le.mpr hτs]
    rintro ⟨k, hk1, hk2, -, hk3⟩
    have hk3' : gridTime T n k < r := WithTop.coe_lt_coe.mp hk3
    have hstep : gridTime T n (k + 1) = gridTime T n k + T / (n + 1) := by
      simp only [gridTime, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have : s < r + (s - r) := by
      calc s ≤ gridTime T n k + T / (n + 1) := hstep ▸ hk2
        _ < r + (s - r) := add_lt_add hk3' hn
    rw [add_tsub_cancel_of_le hrs.le] at this
    exact lt_irrefl s this

/-! ### The cut integral on the grid telescopes -/

/-- The number of grid times `k h`, `k < m`, strictly before `x`. -/
def gridCount (h : ℝ≥0) (m : ℕ) (x : WithTop ℝ≥0) : ℕ :=
  ((Finset.range m).filter fun k : ℕ ↦ (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < x).card

/-- **The telescoping sum along a grid cut by a time `x`**, with where it stops: the sum of the
increments of `g` over the grid steps that start before `x` is `g` at the grid time following `x`
(or the last grid time) minus `g 0`; and that grid time is within one step of `x`. -/
theorem sum_grid_telescope (g : ℝ≥0 → ℝ) (x : WithTop ℝ≥0) (h : ℝ≥0) (m : ℕ) :
    (∑ k ∈ Finset.range m, if (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < x
        then g (((k : ℝ≥0) + 1) * h) - g ((k : ℝ≥0) * h) else 0)
      = g ((gridCount h m x : ℝ≥0) * h) - g 0 ∧
    gridCount h m x ≤ m ∧
    (x ≤ (((gridCount h m x : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) ∨ gridCount h m x = m) ∧
    (gridCount h m x = 0 ∨ ((((gridCount h m x - 1 : ℕ) : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < x) := by
  induction m with
  | zero => simp [gridCount]
  | succ m ih =>
    obtain ⟨hsum, hle, hor, hlast⟩ := ih
    have hcard : gridCount h (m + 1) x = gridCount h m x
        + if (((m : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < x then 1 else 0 := by
      simp only [gridCount, Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [Finset.sum_range_succ, hsum]
    by_cases hm : (((m : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < x
    · have hc : gridCount h m x = m := by
        rcases hor with hx | hx
        · have hmul : (gridCount h m x : ℝ≥0) * h ≤ (m : ℝ≥0) * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hle) zero_le
          exact absurd (hx.trans (WithTop.coe_le_coe.mpr hmul)) (not_le.mpr hm)
        · exact hx
      have hc' : gridCount h (m + 1) x = m + 1 := by simp only [hcard, hc, hm, ↓reduceIte]
      rw [hc', hc, ite_eq_left hm]
      refine ⟨?_, le_rfl, Or.inr rfl, Or.inr ?_⟩
      · push_cast; ring
      · simpa using hm
    · have hc' : gridCount h (m + 1) x = gridCount h m x := by
        simp only [hcard, hm, ↓reduceIte, add_zero]
      rw [hc', ite_eq_right hm, add_zero]
      refine ⟨rfl, hle.trans (Nat.le_succ m), ?_, hlast⟩
      rcases hor with hx | hx
      · exact Or.inl hx
      · exact Or.inl (by rw [hx]; exact not_lt.mp hm)

/-- On the grid of `[0,T]` with `n + 1` steps, the grid time following `x` (or `T`) is within one
step of `x ∧ T`. -/
theorem dist_gridCount_le (T : ℝ≥0) (x : WithTop ℝ≥0) (n : ℕ) :
    dist ((gridCount (T / (n + 1)) (n + 1) x : ℝ≥0) * (T / (n + 1))) (min x T).untopA
      ≤ ((T / (n + 1) : ℝ≥0) : ℝ) := by
  generalize hh : T / (n + 1) = h
  have hT : ((n + 1 : ℕ) : ℝ≥0) * h = T := by
    rw [← hh]; push_cast; exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨-, hle, hor, hlast⟩ := sum_grid_telescope (fun _ ↦ 0) x h (n + 1)
  generalize hc : gridCount h (n + 1) x = c at hle hor hlast ⊢
  have hTr : ((n + 1 : ℕ) : ℝ) * h = T := by exact_mod_cast hT
  have hpT : (c : ℝ) * h ≤ T := by
    rw [← hTr]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (NNReal.coe_nonneg h)
  rw [NNReal.dist_eq, NNReal.coe_mul, NNReal.coe_natCast]
  induction x using WithTop.recTopCoe with
  | top =>
    have hc' : c = n + 1 := hor.resolve_left fun hx ↦ WithTop.coe_ne_top (top_le_iff.mp hx)
    rw [show (min (⊤ : WithTop ℝ≥0) T).untopA = T from rfl, hc', hTr, sub_self, abs_zero]
    exact NNReal.coe_nonneg h
  | coe r =>
    rw [show (min (r : WithTop ℝ≥0) T).untopA = min r T by rw [← WithTop.coe_min]; rfl]
    have hlast' : c = 0 ∨ ((c : ℝ) - 1) * h < r := by
      rcases hlast with h0 | h0
      · exact Or.inl h0
      · by_cases hc0 : c = 0
        · exact Or.inl hc0
        · right
          have h1 : (((c - 1 : ℕ) : ℝ≥0) * h : ℝ≥0) < r := WithTop.coe_lt_coe.mp h0
          have h2 : (((c - 1 : ℕ) : ℝ≥0) * h : ℝ) < r := by exact_mod_cast h1
          rwa [NNReal.coe_natCast, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hc0),
            Nat.cast_one] at h2
    have hh0 : (0 : ℝ) ≤ h := NNReal.coe_nonneg h
    have hr0 : (0 : ℝ) ≤ r := NNReal.coe_nonneg r
    rcases hor with hx | hx
    · have hrx : (r : ℝ) ≤ c * h := by
        have := WithTop.coe_le_coe.mp hx
        exact_mod_cast this
      have hrT : r ≤ T := by
        have : (r : ℝ) ≤ T := hrx.trans hpT
        exact_mod_cast this
      rw [min_eq_left hrT, abs_le]
      rcases hlast' with h0 | h0
      · rw [h0] at hrx ⊢
        push_cast at hrx ⊢
        constructor <;> linarith
      · constructor <;> nlinarith
    · rw [hx] at hpT hlast' ⊢
      push_cast at hpT hlast' ⊢
      rcases le_total T r with hTr' | hrT'
      · rw [min_eq_right (show (T : ℝ) ≤ r by exact_mod_cast hTr'), abs_le]
        constructor <;> linarith
      · have hrT'' : (r : ℝ) ≤ T := by exact_mod_cast hrT'
        rw [min_eq_left hrT'', abs_le]
        rcases hlast' with h0 | h0
        · exact h0.elim
        · constructor <;> nlinarith

/-- On the grid of `[0,T]` with `n + 1` steps, the grid time following `x` tends to `x ∧ T`. -/
theorem tendsto_gridCount (T : ℝ≥0) (x : WithTop ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (gridCount (T / (n + 1)) (n + 1) x : ℝ≥0) * (T / (n + 1))) atTop
      (𝓝 (min x T).untopA) := by
  have hstep : Tendsto (fun n : ℕ ↦ ((T / (n + 1) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using this
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_gridCount_le T x n) hstep)

omit mΩ in
/-- The grid's rectangles are disjoint. -/
theorem pairwiseDisjoint_gridRect (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (n : ℕ) :
    (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint (gridRect T τ n) := by
  intro k _ l _ hkl
  refine Set.disjoint_prod.mpr (Or.inl ?_)
  rcases lt_or_gt_of_ne hkl with h | h
  · exact Set.Ioc_disjoint_Ioc_of_le (gridTime_mono T n (Nat.succ_le_of_lt h))
  · exact (Set.Ioc_disjoint_Ioc_of_le (gridTime_mono T n (Nat.succ_le_of_lt h))).symm

/-- The grid approximation cuts an integrand into the sum of its cuts by the grid's rectangles. -/
theorem restrictPred_stopGrid [IsFiniteMeasure μ] {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (T : ℝ≥0) (n : ℕ) (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    restrictPred (stopGrid T τ n) (measurableSet_stopGrid hτ T n) f
      = ∑ k ∈ Finset.range (n + 1), restrictPred (gridRect T τ n k)
          (measurableSet_gridRect hτ T n k) f := by
  classical
  refine Lp.ext ?_
  have hall : ∀ᵐ z ∂(predMeasure ℱ μ T), ∀ k ∈ Finset.range (n + 1),
      (restrictPred (gridRect T τ n k) (measurableSet_gridRect hτ T n k) f : ℝ≥0 × Ω → ℝ) z
        = (gridRect T τ n k).indicator f z :=
    (eventually_all_finset _).mpr fun k _ ↦ coeFn_indicatorCLM _ _ f
  filter_upwards [coeFn_indicatorCLM _ (measurableSet_stopGrid hτ T n) f,
    Lp.coeFn_fun_finsetSum (Finset.range (n + 1))
      (fun k ↦ restrictPred (gridRect T τ n k) (measurableSet_gridRect hτ T n k) f), hall]
    with z h1 h2 h3
  rw [h1, h2, stopGrid, Finset.indicator_biUnion _ _ (pairwiseDisjoint_gridRect T τ n)]
  exact Finset.sum_congr rfl fun k hk ↦ (h3 k hk).symm

/-- The integral of the grid approximation: the sum over the grid steps that start before `τ` of the
increments of the integral of `f`. -/
theorem itoAt_stopGrid [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T s : ℝ≥0) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (n : ℕ)
    (f : Lp ℝ 2 (predMeasure ℱ μ T)) :
    itoAt hB j T s (restrictPred (stopGrid T τ n) (measurableSet_stopGrid hτ T n) f)
      = ∑ k ∈ Finset.range (n + 1), indicatorCLM (gridEvent T τ n k)
          (ℱ.le _ _ (measurableSet_gridEvent hτ T n k))
          (itoAt hB j T (min s (gridTime T n (k + 1))) f
            - itoAt hB j T (min s (gridTime T n k)) f) := by
  rw [restrictPred_stopGrid hτ, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ itoAt_restrict_Ioc hB j T s
    (gridTime_mono T n (Nat.le_succ k)) (measurableSet_gridEvent hτ T n k) f

/-- The continuous version is frozen after the horizon. -/
theorem itoCont_min [IsFiniteMeasure μ] (j : J) (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T))
    (u : ℝ≥0) : itoCont B j T f (min u T) = itoCont B j T f u := by
  simp only [itoCont, min_assoc, min_self]

/-! ### The stopped integral -/

/-- **The integral stopped at a stopping time.** For a stopping time `τ` of the filtration carrying
the sources, the continuous version of `∫ f dBʲ` read at `t ∧ τ` is almost surely the continuous
version of `∫ 1{s ≤ τ} f dBʲ` read at `t`. -/
theorem itoCont_stopSet [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (t : ℝ≥0) :
    itoCont B j T (restrictPred (stopSet τ) (measurableSet_stopSet hτ) f) t
      =ᵐ[μ] stoppedProcess (itoCont B j T f) τ t := by
  classical
  set s := min t T
  set M := itoCont B j T f
  set N := restrictPred (stopSet τ) (measurableSet_stopSet hτ) f
  set F : ℕ → Lp ℝ 2 (predMeasure ℱ μ T) :=
    fun n ↦ restrictPred (stopGrid T τ n) (measurableSet_stopGrid hτ T n) f
  -- the approximants converge to the cut integrand
  have hF : Tendsto F atTop (𝓝 N) := by
    refine tendsto_indicatorCLM _ _ ?_ f
    have hsupp : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) := by
      rw [predMeasure_eq_restrict]
      exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)
    filter_upwards [hsupp] with z hz
    obtain ⟨⟨hz0, hzT⟩, -⟩ := hz
    exact eventually_mem_stopGrid_iff T τ hz0 hzT z.2
  have hm1 : TendstoInMeasure μ (fun n ↦ ⇑(itoAt hB j T s (F n))) atTop ⇑(itoAt hB j T s N) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ?_
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
      (((itoAt hB j T s).continuous.tendsto N).comp hF)
  -- the approximants pathwise
  have hver : ∀ᵐ ω ∂μ, ∀ n k : ℕ,
      M (min s (gridTime T n k)) ω = (itoAt hB j T (min s (gridTime T n k)) f : Ω → ℝ) ω := by
    refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ ?_
    have h := itoCont_version hB j T f (min s (gridTime T n k))
    rwa [min_eq_left ((min_le_left _ _).trans (min_le_right t T))] at h
  have hpath : ∀ n, ⇑(itoAt hB j T s (F n)) =ᵐ[μ]
      fun ω ↦ M (min s ((gridCount (T / (n + 1)) (n + 1) (τ ω) : ℝ≥0) * (T / (n + 1)))) ω := by
    intro n
    rw [itoAt_stopGrid hB j T s hτ n f]
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range (n + 1),
        (indicatorCLM (gridEvent T τ n k) (ℱ.le _ _ (measurableSet_gridEvent hτ T n k))
          (itoAt hB j T (min s (gridTime T n (k + 1))) f
            - itoAt hB j T (min s (gridTime T n k)) f) : Ω → ℝ) ω
        = (gridEvent T τ n k).indicator (fun ω ↦
            (itoAt hB j T (min s (gridTime T n (k + 1))) f : Ω → ℝ) ω
              - (itoAt hB j T (min s (gridTime T n k)) f : Ω → ℝ) ω) ω := by
      refine (eventually_all_finset _).mpr fun k _ ↦ ?_
      filter_upwards [coeFn_indicatorCLM (gridEvent T τ n k)
          (ℱ.le _ _ (measurableSet_gridEvent hτ T n k))
          (itoAt hB j T (min s (gridTime T n (k + 1))) f
            - itoAt hB j T (min s (gridTime T n k)) f),
        Lp.coeFn_sub (itoAt hB j T (min s (gridTime T n (k + 1))) f)
          (itoAt hB j T (min s (gridTime T n k)) f)] with ω h1 h2
      rw [h1]
      by_cases hω : ω ∈ gridEvent T τ n k
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, h2, Pi.sub_apply]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (n + 1)) (fun k ↦ indicatorCLM
        (gridEvent T τ n k) (ℱ.le _ _ (measurableSet_gridEvent hτ T n k))
        (itoAt hB j T (min s (gridTime T n (k + 1))) f - itoAt hB j T (min s (gridTime T n k)) f)),
      hall, hver] with ω h1 h2 h3
    rw [h1]
    have htel := (sum_grid_telescope (fun u ↦ M (min s u) ω) (τ ω) (T / (n + 1)) (n + 1)).1
    rw [show M (min s 0) ω = 0 by rw [min_eq_right zero_le]; exact itoCont_zero j T f ω,
      sub_zero] at htel
    rw [← htel]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [h2 k hk]
    simp only [Set.indicator_apply, gridEvent, Set.mem_ofPred_eq]
    rw [← h3 n (k + 1), ← h3 n k]
    simp only [gridTime, Nat.cast_add, Nat.cast_one]
  have hm2 : TendstoInMeasure μ (fun n ↦ ⇑(itoAt hB j T s (F n))) atTop
      (stoppedProcess M τ t) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ Lp.aestronglyMeasurable _) ?_
    filter_upwards [ae_all_iff.mpr hpath, itoCont_continuous hB j T f] with ω hω hc
    simp_rw [hω]
    have hlim : Tendsto (fun n : ℕ ↦ M (min s ((gridCount (T / (n + 1)) (n + 1) (τ ω) : ℝ≥0)
        * (T / (n + 1)))) ω) atTop (𝓝 (M (min s (min (τ ω) T).untopA) ω)) :=
      ((hc.comp (continuous_const.min continuous_id)).tendsto _).comp
        (tendsto_gridCount T (τ ω))
    convert hlim using 2
    simp only [stoppedProcess, M]
    rw [← itoCont_min j T f, ← itoCont_min j T f (min s _)]
    congr 1
    have e : ∀ a b : ℝ≥0, min a (min a b) = min a b := fun a b ↦ by rw [← min_assoc, min_self]
    induction τ ω using WithTop.recTopCoe with
    | top =>
      have e1 : (min (t : WithTop ℝ≥0) ⊤).untopA = t := by rw [min_top_right]; rfl
      have e2 : (min (⊤ : WithTop ℝ≥0) T).untopA = T := by rw [min_top_left]; rfl
      rw [e1, e2]
      simp only [s, min_assoc, min_self]
    | coe r =>
      rw [← WithTop.coe_min, ← WithTop.coe_min]
      change min (min t r) T = min (min s (min r T)) T
      simp only [s, min_comm, min_left_comm, e]
  exact (itoCont_version hB j T N t).trans (tendstoInMeasure_ae_unique hm1 hm2)

/-- Two processes with almost surely continuous paths that agree almost surely at each time agree
almost surely at all times. -/
theorem ae_forall_eq_of_continuous {E : Type*} [TopologicalSpace E] [T2Space E]
    {X Y : ℝ≥0 → Ω → E} (hX : ∀ᵐ ω ∂μ, Continuous fun t ↦ X t ω)
    (hY : ∀ᵐ ω ∂μ, Continuous fun t ↦ Y t ω) (h : ∀ t, X t =ᵐ[μ] Y t) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω = Y t ω := by
  have h1 : DenseRange (fun q : ℚ ↦ (q : ℝ)) := Rat.denseRange_cast
  have hs : Function.Surjective Real.toNNReal := fun x ↦ ⟨(x : ℝ), Real.toNNReal_coe⟩
  have h2 : DenseRange Real.toNNReal := hs.denseRange
  have hd : DenseRange (fun q : ℚ ↦ Real.toNNReal q) := h2.comp h1 continuous_real_toNNReal
  filter_upwards [hX, hY, ae_all_iff.mpr fun q : ℚ ↦ h (Real.toNNReal q)] with ω hx hy hq
  have hext := Continuous.ext_on hd hx hy (by rintro _ ⟨q, rfl⟩; exact hq q)
  exact fun t ↦ congrFun hext t

omit mΩ in
/-- Reading a path at `t ∧ x` is continuous in `t`. -/
theorem continuous_untopA_min (x : WithTop ℝ≥0) :
    Continuous fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) x).untopA := by
  induction x using WithTop.recTopCoe with
  | top =>
    have he : (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) ⊤).untopA) = id :=
      funext fun t ↦ by rw [min_top_right]; rfl
    rw [he]; exact continuous_id
  | coe r =>
    have he : (fun t : ℝ≥0 ↦ (min (t : WithTop ℝ≥0) r).untopA) = fun t ↦ min t r :=
      funext fun t ↦ by rw [← WithTop.coe_min]; rfl
    rw [he]; exact continuous_id.min continuous_const

/-- **The integral stopped at a stopping time, at all times at once**: almost surely, for every `t`,
the continuous version of `∫ 1{s ≤ τ} f dBʲ` at `t` is the continuous version of `∫ f dBʲ` at
`t ∧ τ`. -/
theorem itoCont_stopSet_all [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) (j : J)
    (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ t, itoCont B j T (restrictPred (stopSet τ) (measurableSet_stopSet hτ) f) t ω
      = stoppedProcess (itoCont B j T f) τ t ω := by
  refine ae_forall_eq_of_continuous (itoCont_continuous hB j T _) ?_ (itoCont_stopSet hB j T f hτ)
  filter_upwards [itoCont_continuous hB j T f] with ω hω
  exact hω.comp (continuous_untopA_min (τ ω))

/-- **The test of the risk: the multi-source integral stopped at a stopping time.** On one
filtration carrying the sources, for a stopping time `τ`, almost surely, for every `t`,
`Σₖ ∫₀^{t∧τ} fₖ dBᵏ = Σₖ ∫₀^t 1{s ≤ τ} fₖ dBᵏ` for the continuous versions. -/
theorem itoVecCont_stopSet [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    ∀ᵐ ω ∂μ, ∀ t, itoVecCont B T (fun k ↦ restrictPred (stopSet τ) (measurableSet_stopSet hτ) (f k))
      t ω = stoppedProcess (itoVecCont B T f) τ t ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦ itoCont_stopSet_all hB k T (f k) hτ] with ω hω t
  simp only [itoVecCont, stoppedProcess] at hω ⊢
  exact Finset.sum_congr rfl fun k _ ↦ hω k t

end ItoFiltration
end
end MindFormal
