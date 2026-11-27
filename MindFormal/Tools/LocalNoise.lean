import MindFormal.Tools.BoxNoise
set_option linter.style.header false

/-!
**A loading bound on a region, for noise that depends on the state.** The integral of an integrand
is zero, up to a time, on almost every path along which the integrand's squared size up to that time
is zero: by the exponential bound with a bracket below `1/(n+1)` (`itoVecCont_exp_bound_abs`) the
integral reaches a given size there with chance at most `2 exp(-a²(n+1)/2)`, for every `n`, hence
zero; rational times and sizes and the continuity of the integral give every time
(`itoVecCont_eq_zero_of_sqIntegral`). The integral is additive, path by path (`itoVecCont_add`).

So a row of the state's own driver is, up to a time, its cut where the row's loading along the state
is at most `G` (`StateNoise.cutDriver`), on almost every path along which the loading is at most `G`
at almost every time up to it (`StateNoise.driverPath_eq_cutDriver`); and the cut has the
exponential
tail of an integrand bounded by `G` (`StateNoise.cutDriver_tail`). A bound on the loading over a
region the state stays in thus bounds the driver's excursions there, with no bound outside it.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- **The integral is additive, path by path**: almost surely at all times. -/
theorem itoVecCont_add [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f g : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t, itoVecCont B T (fun j ↦ f j + g j) t ω =
      itoVecCont B T f t ω + itoVecCont B T g t ω := by
  have h : ∀ j, ∀ᵐ ω ∂μ, ∀ t, itoCont B j T (f j + g j) t ω =
      itoCont B j T (f j) t ω + itoCont B j T (g j) t ω := by
    intro j
    refine ae_forall_eq_of_continuous (itoCont_continuous hB j T _) ?_ fun t ↦ ?_
    · filter_upwards [itoCont_continuous hB j T (f j), itoCont_continuous hB j T (g j)]
        with ω h1 h2 using h1.add h2
    · filter_upwards [itoCont_version hB j T (f j + g j) t, itoCont_version hB j T (f j) t,
        itoCont_version hB j T (g j) t,
        Lp.coeFn_add (itoAt hB j T (min t T) (f j)) (itoAt hB j T (min t T) (g j))]
        with ω h1 h2 h3 h4
      rw [h1, map_add, h4, Pi.add_apply, h2, h3]
  filter_upwards [ae_all_iff.mpr h] with ω hω t
  simp only [itoVecCont, hω, Finset.sum_add_distrib]

/-- A fixed linear functional commutes with the common-source stochastic
integral, on one event for every time. This preserves cancellations between
correlated coordinate loadings before any tail bound is taken. -/
theorem itoVecCont_linear [Fintype J] [IsProbabilityMeasure μ]
    {I : Type*} [Fintype I] (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0)
    (f : I → J → Lp ℝ 2 (predMeasure ℱ μ T)) (a : I → ℝ) :
    ∀ᵐ ω ∂μ, ∀ t,
      itoVecCont B T (fun j ↦ ∑ i, a i • f i j) t ω =
        ∑ i, a i * itoVecCont B T (f i) t ω := by
  have h (j : J) : ∀ᵐ ω ∂μ, ∀ t,
      itoCont B j T (∑ i, a i • f i j) t ω = ∑ i, a i * itoCont B j T (f i j) t ω := by
    refine ae_forall_eq_of_continuous (itoCont_continuous hB j T _) ?_ (fun t ↦ ?_)
    · filter_upwards [ae_all_iff.mpr fun i ↦ itoCont_continuous hB j T (f i j)] with ω hω
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hω i)
    · filter_upwards [itoCont_version hB j T (∑ i, a i • f i j) t,
      ae_all_iff.mpr fun i ↦ itoCont_version hB j T (f i j) t,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ a i • itoAt hB j T (min t T) (f i j)),
      ae_all_iff.mpr fun i ↦ Lp.coeFn_smul (a i) (itoAt hB j T (min t T) (f i j))]
        with ω h1 h2 h3 h4
      rw [h1, map_sum]
      simp only [map_smul]
      rw [h3]
      apply Finset.sum_congr rfl
      intro i _
      rw [h4 i, Pi.smul_apply, smul_eq_mul, ← h2 i]
  filter_upwards [ae_all_iff.mpr h] with ω hω t
  simp only [itoVecCont, hω, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The integral vanishes where the integrand does**: almost surely, up to every time within the
horizon up to which the integrand's squared size is zero, the integral is zero. -/
theorem itoVecCont_eq_zero_of_sqIntegral [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} (g : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, sqIntegral t (fun z j ↦ g j z) ω = 0 →
      ∀ s ≤ t, itoVecCont B T g s ω = 0 := by
  -- the paths with zero squared size up to `t` on which the integral reaches `a` are null
  have hnull : ∀ (a : ℝ), 0 < a → ∀ t ≤ T, μ {ω | (∃ s ≤ t, a ≤ |itoVecCont B T g s ω|) ∧
      sqIntegral t (fun z j ↦ g j z) ω = 0} = 0 := by
    intro a ha t ht
    have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * Real.exp (-a ^ 2 /
        (2 * ((n : ℝ) + 1)⁻¹)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ -a ^ 2 / (2 * ((n : ℝ) + 1)⁻¹)) atTop atBot := by
        have he : (fun n : ℕ ↦ -a ^ 2 / (2 * ((n : ℝ) + 1)⁻¹)) =
            fun n : ℕ ↦ -(a ^ 2 / 2) * ((n : ℝ) + 1) := by
          funext n
          field_simp
        rw [he]
        exact Tendsto.const_mul_atTop_of_neg (by nlinarith [sq_pos_of_pos ha])
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul 2
      rw [mul_zero] at h2
      simpa using ENNReal.tendsto_ofReal h2
    refine le_antisymm (ge_of_tendsto' hlim fun n ↦ ?_) zero_le
    have hV : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hsub : {ω | (∃ s ≤ t, a ≤ |itoVecCont B T g s ω|) ∧
        sqIntegral t (fun z j ↦ g j z) ω = 0} ⊆ {ω | (∃ s ≤ t, a ≤ |itoVecCont B T g s ω|) ∧
        sqIntegral t (fun z j ↦ g j z) ω ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)} :=
      fun ω h ↦ ⟨h.1, h.2 ▸ zero_le⟩
    exact (measure_mono hsub).trans (itoVecCont_exp_bound_abs hB g ht ha hV)
  -- rational times and sizes
  have hae : ∀ᵐ ω ∂μ, ∀ (k : ℕ) (q : ℚ), (q : ℝ).toNNReal ≤ T →
      ω ∉ {ω | (∃ s ≤ (q : ℝ).toNNReal, 1 / ((k : ℝ) + 1) ≤ |itoVecCont B T g s ω|) ∧
        sqIntegral (q : ℝ).toNNReal (fun z j ↦ g j z) ω = 0} := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun q ↦ ?_
    by_cases hq : (q : ℝ).toNNReal ≤ T
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (hnull (1 / ((k : ℝ) + 1)) (by positivity) _ hq)]
        with ω hω _ using hω
    · exact Eventually.of_forall fun ω h ↦ absurd h hq
  filter_upwards [hae, (itoVecCont_spec hB T g).1] with ω hω hc t ht hsq
  have hbefore : ∀ s < t, itoVecCont B T g s ω = 0 := by
    intro s hst
    obtain ⟨q, hsq', hqt⟩ := exists_rat_btwn (show (s : ℝ) < t from hst)
    have hqT : (q : ℝ).toNNReal ≤ T :=
      (Real.toNNReal_le_iff_le_coe.mpr hqt.le).trans ht
    have hsq0 : sqIntegral (q : ℝ).toNNReal (fun z j ↦ g j z) ω = 0 := by
      refine le_antisymm ((lintegral_mono_set (Ioc_subset_Ioc_right ?_)).trans hsq.le) zero_le
      exact Real.toNNReal_le_iff_le_coe.mpr hqt.le
    have hsle : s ≤ (q : ℝ).toNNReal := by
      rw [← Real.toNNReal_coe (r := s)]
      exact Real.toNNReal_le_toNNReal hsq'.le
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
    exact hω k q hqT ⟨⟨s, hsle, hk.le⟩, hsq0⟩
  intro s hs
  rcases hs.lt_or_eq with hst | rfl
  · exact hbefore s hst
  · rcases (zero_le : (0 : ℝ≥0) ≤ s).lt_or_eq with hpos | h0
    · have hcl : IsClosed {r | itoVecCont B T g r ω = 0} := isClosed_eq hc continuous_const
      have hmem : s ∈ closure (Ico 0 s) := by
        rw [closure_Ico hpos.ne]; exact ⟨zero_le, le_rfl⟩
      exact hcl.closure_subset_iff.mpr (fun r hr ↦ hbefore r hr.2) hmem
    · rw [← h0]
      exact (itoVecCont_spec hB T g).2.1 ω

/-- The exponential price of a projected loading. An exactly zero
loading has zero price, independently of the coordinate-row loadings. -/
def projectedNoisePrice (a σ : ℝ) (H : ℝ≥0) : ℝ :=
  if σ = 0 then 0 else 2 * Real.exp (-a ^ 2 / (2 * (σ ^ 2 * H)))

theorem projectedNoisePrice_nonneg (a σ : ℝ) (H : ℝ≥0) : 0 ≤ projectedNoisePrice a σ H := by
  unfold projectedNoisePrice
  split_ifs <;> positivity

/-- The maximal bound on the bracket event, including zero loading and
zero horizon. The stopped exponential inequality is applied before any
enclosure event is intersected; no conditioning or independence is used. -/
theorem itoVecCont_bracket_tail [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {T H : ℝ≥0} (hH : H ≤ T)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {a σ : ℝ} (ha : 0 < a) :
    μ.real {ω | (∃ t ≤ H, a ≤ |itoVecCont B T f t ω|) ∧
      sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal (σ ^ 2 * H)} ≤
        projectedNoisePrice a σ H := by
  by_cases hσ : σ = 0
  · have hn : μ {ω | (∃ t ≤ H, a ≤ |itoVecCont B T f t ω|) ∧
        sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal (σ ^ 2 * H)} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [itoVecCont_eq_zero_of_sqIntegral hB f] with ω hω hmem
      obtain ⟨⟨t, ht, he⟩, hsq⟩ := hmem
      have hz : sqIntegral H (fun z j ↦ f j z) ω = 0 := by
        simpa only [hσ, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero,
          nonpos_iff_eq_zero] using hsq
      rw [hω H hH hz t ht, abs_zero] at he
      exact (not_le.mpr ha) he
    rw [measureReal_def, hn, ENNReal.toReal_zero, projectedNoisePrice, ite_eq_left hσ]
  · by_cases h0 : H = 0
    · have he : {ω | (∃ t ≤ H, a ≤ |itoVecCont B T f t ω|) ∧
          sqIntegral H (fun z j ↦ f j z) ω ≤ ENNReal.ofReal (σ ^ 2 * H)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ω ⟨⟨t, ht, he⟩, _⟩
        have ht0 : t = 0 := by simpa only [h0, nonpos_iff_eq_zero] using ht
        rw [ht0, (itoVecCont_spec hB T f).2.1 ω, abs_zero] at he
        exact (not_le.mpr ha) he
      rw [he, measureReal_empty]
      exact projectedNoisePrice_nonneg _ _ _
    · have hH0 : (0 : ℝ) < H := by exact_mod_cast (pos_iff_ne_zero.mpr h0)
      have hV : 0 < σ ^ 2 * (H : ℝ) := mul_pos (sq_pos_of_ne_zero hσ) hH0
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (itoVecCont_exp_bound_abs hB f hH ha hV)
      rw [ENNReal.toReal_ofReal (by positivity)] at he
      simpa only [projectedNoisePrice, ite_eq_right hσ, measureReal_def] using he

namespace StateNoise

variable {I : Type*} [Fintype I] [Fintype J] (S : StateNoise μ ℱ I J)

/-- Where row `i` of the amplitude, read at the state's class, has squared size at most `G²`. -/
def rowWithin [IsProbabilityMeasure μ] (i : I) (G : ℝ) : Set (ℝ≥0 × Ω) :=
  {z | ∑ k, (S.coeff.amp z (S.stateLp z) i k) ^ 2 ≤ G ^ 2}

theorem measurableSet_rowWithin [IsProbabilityMeasure μ] (i : I) (G : ℝ) :
    MeasurableSet[ℱ.predictable] (S.rowWithin i G) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  exact measurableSet_le (Finset.measurable_sum _ fun k _ ↦
    ((S.coeff.stronglyMeasurable_amp (Lp.stronglyMeasurable S.stateLp).measurable i
      k).measurable.pow_const 2)) measurable_const

/-- **The row's cut innovation**: the integral of row `i` of the amplitude at the state, cut where
its loading is at most `G`. -/
def cutDriver [IsProbabilityMeasure μ] (i : I) (G : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  itoVecCont S.sources S.horizon (fun k ↦ restrictPred (S.rowWithin i G)
    (S.measurableSet_rowWithin i G) (S.coeff.ampLp S.stateLp i k)) t ω

/-- **The cut innovation has the exponential tail of a loading at most `G`**: for `G ≠ 0` it reaches
`a > 0` in absolute value by `H` with chance at most `2 exp(-a²/(2G²H))`; for `G = 0` it is zero. -/
theorem cutDriver_tail [IsProbabilityMeasure μ] (i : I) {G : ℝ} (hG : G ≠ 0) (H : ℝ≥0) {a : ℝ}
    (ha : 0 < a) :
    μ.real {ω | ∃ t ≤ H, a ≤ |S.cutDriver i G t ω|} ≤
      2 * Real.exp (-a ^ 2 / (2 * (G ^ 2 * H))) := by
  have hA := S.measurableSet_rowWithin i G
  rw [← sq_abs G]
  refine itoVecCont_exp_bounded S.brownian _ (abs_pos.mpr hG) ?_ H ha
  rw [sq_abs]
  filter_upwards [ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM _ hA (S.coeff.ampLp S.stateLp i k),
    ae_all_iff.mpr fun k ↦ S.coeff.coeFn_ampLp S.stateLp i k] with z h1 h2
  by_cases hz : z ∈ S.rowWithin i G
  · have he : ∀ k, (restrictPred (S.rowWithin i G) hA (S.coeff.ampLp S.stateLp i k) :
        ℝ≥0 × Ω → ℝ) z = S.coeff.amp z (S.stateLp z) i k := fun k ↦ by
      change (indicatorCLM (S.rowWithin i G) hA (S.coeff.ampLp S.stateLp i k) : _ → ℝ) z = _
      rw [h1 k, Set.indicator_of_mem hz, h2 k]
    simp only [he]
    exact hz
  · have he : ∀ k, (restrictPred (S.rowWithin i G) hA (S.coeff.ampLp S.stateLp i k) :
        ℝ≥0 × Ω → ℝ) z = 0 := fun k ↦ by
      change (indicatorCLM (S.rowWithin i G) hA (S.coeff.ampLp S.stateLp i k) : _ → ℝ) z = _
      rw [h1 k, Set.indicator_of_notMem hz]
    simp only [he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity

/-- A cut at loading zero drives nothing: almost surely at all times. -/
theorem cutDriver_zero [IsProbabilityMeasure μ] (i : I) :
    ∀ᵐ ω ∂μ, ∀ t, S.cutDriver i 0 t ω = 0 := by
  have hA := S.measurableSet_rowWithin i 0
  refine itoVecCont_eq_zero S.brownian S.horizon fun k ↦ Lp.ext ?_
  filter_upwards [coeFn_indicatorCLM _ hA (S.coeff.ampLp S.stateLp i k),
    S.coeff.coeFn_ampLp S.stateLp i k, Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ S.horizon)]
    with z h1 h2 h3
  change (indicatorCLM _ hA (S.coeff.ampLp S.stateLp i k) : _ → ℝ) z = _
  rw [h1, h3]
  by_cases hz : z ∈ S.rowWithin i 0
  · rw [Set.indicator_of_mem hz, h2]
    have h0 : ∑ k, (S.coeff.amp z (S.stateLp z) i k) ^ 2 ≤ 0 := by
      have := hz
      simp only [rowWithin, Set.mem_ofPred_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at this
      exact this
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg
      (S.coeff.amp z (S.stateLp z) i l))).mp (le_antisymm h0 (Finset.sum_nonneg fun l _ ↦
        sq_nonneg _)) k (Finset.mem_univ k)
    exact pow_eq_zero_iff two_ne_zero |>.mp hk
  · rw [Set.indicator_of_notMem hz]
    rfl

/-- **The driver is its cut where the loading stays within `G`**: almost surely, up to every time
within the horizon up to which row `i`'s loading along the state is at most `G` at almost every
time, row `i` of the driver is the row's cut innovation. -/
theorem driverPath_eq_cutDriver [IsProbabilityMeasure μ] (i : I) (G : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t ≤ S.horizon, (∀ᵐ s ∂timeMeasure, s ∈ Ioc 0 t →
      ∑ k, (S.coeff.amp (s, ω) (S.state s ω) i k) ^ 2 ≤ G ^ 2) →
      ∀ s ≤ t, S.driverPath s ω i = S.cutDriver i G s ω := by
  have hA := S.measurableSet_rowWithin i G
  set f := S.coeff.ampLp S.stateLp i
  set gA : J → Lp ℝ 2 (predMeasure ℱ μ S.horizon) := fun k ↦ restrictPred _ hA (f k)
  set gN : J → Lp ℝ 2 (predMeasure ℱ μ S.horizon) := fun k ↦ restrictPred _ hA.compl (f k)
  have hsplit : (fun k ↦ gA k + gN k) = f := funext fun k ↦ by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (gA k) (gN k), coeFn_indicatorCLM _ hA (f k),
      coeFn_indicatorCLM _ hA.compl (f k)] with z h0 h1 h2
    rw [h0, Pi.add_apply]
    change (indicatorCLM _ hA (f k) : _ → ℝ) z + (indicatorCLM _ hA.compl (f k) : _ → ℝ) z = _
    rw [h1, h2, Set.indicator_self_add_compl_apply]
  -- the state's class is the state at almost every time
  have hst : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 S.horizon)),
      S.stateLp (s, ω) = S.state s ω := by
    refine ae_ae_of_ae_predMeasure (P := fun z ↦ S.stateLp z = S.state z.1 z.2) ?_
      S.memLp_state.coeFn_toLp
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (Lp.stronglyMeasurable S.stateLp).measurableSet_eq_fun
      (StronglyAdapted.isStronglyPredictable_of_leftContinuous S.state_spec.1.2.1
        fun ω _ ↦ (S.state_spec.1.1 ω).continuousWithinAt)
  -- the cut away part is the amplitude off the region, at almost every time
  have hgN : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 S.horizon)), ∀ k,
      gN k (s, ω) = (S.rowWithin i G)ᶜ.indicator
        (fun z ↦ S.coeff.amp z (S.stateLp z) i k) (s, ω) := by
    refine ae_ae_of_ae_predMeasure (ℱ := ℱ) (P := fun z ↦ ∀ k, gN k z = (S.rowWithin i G)ᶜ.indicator
      (fun z ↦ S.coeff.amp z (S.stateLp z) i k) z) ?_ ?_
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦ (Lp.stronglyMeasurable (gN k)).measurableSet_eq_fun
        ((S.coeff.stronglyMeasurable_amp (Lp.stronglyMeasurable S.stateLp).measurable i
          k).indicator hA.compl)
    · filter_upwards [ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM _ hA.compl (f k),
        ae_all_iff.mpr fun k ↦ S.coeff.coeFn_ampLp S.stateLp i k] with z h1 h2 k
      change (indicatorCLM _ hA.compl (f k) : _ → ℝ) z = _
      rw [h1 k]
      by_cases hz : z ∈ (S.rowWithin i G)ᶜ
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, h2 k]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  filter_upwards [S.driverPath_ae, itoVecCont_add S.brownian _ gA gN,
    itoVecCont_eq_zero_of_sqIntegral S.brownian gN, hst, hgN] with ω hdr hadd hzero hst' hgN'
    t ht hload s hs
  have hsq : sqIntegral t (fun z j ↦ gN j z) ω = 0 := by
    have hz : ∀ᵐ r ∂(timeMeasure.restrict (Ioc 0 t)), ∑ j, ‖gN j (r, ω)‖ₑ ^ 2 = 0 := by
      have h1 := (ae_restrict_iff' measurableSet_Ioc).mpr hload
      have h2 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) hst'
      have h3 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) hgN'
      filter_upwards [h1, h2, h3, ae_restrict_mem measurableSet_Ioc] with r hr1 hr2 hr3 hr4
      have hin : (r, ω) ∈ S.rowWithin i G := by
        change ∑ k, (S.coeff.amp (r, ω) (S.stateLp (r, ω)) i k) ^ 2 ≤ G ^ 2
        rw [hr2]
        exact hr1
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hr3 j, Set.indicator_of_notMem (not_not.mpr hin)]
      simp
    unfold sqIntegral
    rw [lintegral_congr_ae hz]
    simp
  rw [hdr s i]
  change itoVecCont S.sources S.horizon f s ω = _
  rw [← hsplit, hadd s, hzero t ht hsq s hs, add_zero]
  rfl

end StateNoise

end ItoFiltration

end
end MindFormal
