import MindFormal.Chapters.Ch08.ValueWriter
import MindFormal.Tools.ItoStopping
import MindFormal.Tools.ItoMartingale
import MindFormal.Tools.PredictableAgreement
import MindFormal.Equations.BoxCoefficients
import MindFormal.Run.OwnLoading
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
13.18 (P1), its actual half: on the mind's run on its own noise, a value contrast stays constant
through an interval exactly when both its III drift and its innovation loading (the mind's own)
vanish at almost every time there (`StateExperiment.own_contrast_const_iff`). The tools: the vector
integral's mean square and the isometry of its increments (`itoVecCont_sq`,
`integral_sq_itoVecCont_sub`, from the martingale property); a quantity whose increments are of
second order in the length does not grow (`le_of_sq_increments`); the integral of an integrand cut
to a predictable `[0, τ]` is the integral up to `τ` and constant after it (`itoVecCont_cut`), so
where the integral moves at most linearly up to `τ` the integrand vanishes there
(`zero_of_pred_lipschitz`); and the contrast's accounting on each truncation level, cut to the
level's exit, below which its drift is bounded by the box at the level's radius and clamp. Nothing
here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
open MathFin.ItoIntegralL2 (timeMeasure)

/-- A quantity whose increments over every subinterval of [a,b] are at most C² times the squared
length does not grow from a to b: summing over n equal pieces bounds the growth by C²(b−a)²/n. -/
theorem le_of_sq_increments {Φ : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → Φ t - Φ s ≤ C ^ 2 * (t - s) ^ 2) : Φ b ≤ Φ a := by
  have hn : ∀ k : ℕ, Φ b - Φ a ≤ C ^ 2 * (b - a) ^ 2 / (k + 1) := by
    intro k
    set δ := (b - a) / (k + 1) with hδdef
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hδ : 0 ≤ δ := div_nonneg (by linarith) hk.le
    have hend : a + ((k + 1 : ℕ) : ℝ) * δ = b := by
      push_cast; rw [hδdef]; field_simp; ring
    have htel : Φ b - Φ a = ∑ m ∈ Finset.range (k + 1),
        (Φ (a + ((m + 1 : ℕ) : ℝ) * δ) - Φ (a + (m : ℝ) * δ)) := by
      rw [Finset.sum_range_sub (fun m : ℕ ↦ Φ (a + (m : ℝ) * δ)), hend]
      simp
    rw [htel]
    calc ∑ m ∈ Finset.range (k + 1), (Φ (a + ((m + 1 : ℕ) : ℝ) * δ) - Φ (a + (m : ℝ) * δ))
        ≤ ∑ _m ∈ Finset.range (k + 1), C ^ 2 * δ ^ 2 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmk : (m : ℝ) + 1 ≤ k + 1 := by
            have := Finset.mem_range.mp hm
            exact_mod_cast this
          have h1 := h (a + (m : ℝ) * δ) (a + ((m + 1 : ℕ) : ℝ) * δ)
            (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by push_cast; nlinarith)
            (by rw [← hend]; push_cast; nlinarith)
          have he : a + ((m + 1 : ℕ) : ℝ) * δ - (a + (m : ℝ) * δ) = δ := by push_cast; ring
          rwa [he] at h1
      _ = C ^ 2 * (b - a) ^ 2 / (k + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδdef]
          push_cast
          field_simp
  by_contra hlt
  have hpos : 0 < Φ b - Φ a := by linarith [not_le.mp hlt]
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ 2 * (b - a) ^ 2 / (Φ b - Φ a))
  have h1 := hn k
  have hk1 : C ^ 2 * (b - a) ^ 2 / (Φ b - Φ a) < k + 1 := by linarith
  rw [div_lt_iff₀ hpos] at hk1
  rw [le_div_iff₀ (by positivity)] at h1
  linarith

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- **The vector integral's mean square**: at a time u within the horizon it is square integrable,
and its mean square is the sum of the integrands' squared norms cut to (0,u]. -/
theorem itoVecCont_sq [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {u : ℝ≥0} (huT : u ≤ T) :
    MemLp (itoVecCont B T f u) 2 μ ∧
      ∫ ω, itoVecCont B T f u ω ^ 2 ∂μ = ∑ k, ‖cut μ T u (f k)‖ ^ 2 := by
  have hv := (itoVecCont_spec hB T f).2.2.2 u
  rw [min_eq_left huT] at hv
  have hF : itoVecCont B T f u =ᵐ[μ] ⇑(∑ j, itoAt hB j T u (f j)) := by
    filter_upwards [hv, Lp.coeFn_finsetSum Finset.univ fun j ↦ itoAt hB j T u (f j)] with ω h1 h2
    rw [h1, h2, Finset.sum_apply]
  refine ⟨(Lp.memLp _).ae_eq hF.symm, ?_⟩
  rw [← itoVecAt_norm_sq hB T u f, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- **The increment isometry**: for s ≤ t within the horizon, the mean square of the vector
integral's increment over (s,t] is the integrands' squared norms cut to (0,t] less those cut to
(0,s]. The cross term is the mean square at s, by the martingale property. -/
theorem integral_sq_itoVecCont_sub [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {s t : ℝ≥0}
    (hst : s ≤ t) (htT : t ≤ T) :
    ∫ ω, (itoVecCont B T f t ω - itoVecCont B T f s ω) ^ 2 ∂μ =
      ∑ k, ‖cut μ T t (f k)‖ ^ 2 - ∑ k, ‖cut μ T s (f k)‖ ^ 2 := by
  obtain ⟨hXt, ht⟩ := itoVecCont_sq hB T f htT
  obtain ⟨hXs, hs⟩ := itoVecCont_sq hB T f (hst.trans htT)
  set X := itoVecCont B T f
  have hmart : Martingale X ℱ μ := itoVecCont_martingale hB T f
  have hadapt := (itoVecCont_spec hB T f).2.2.1
  have hint : Integrable (X s * X t) μ := hXs.integrable_mul hXt
  have hcross : ∫ ω, X s ω * X t ω ∂μ = ∫ ω, X s ω ^ 2 ∂μ := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hadapt s) hint
      (hXt.integrable one_le_two)
    have hc := hmart.condExp_ae_eq hst
    calc ∫ ω, X s ω * X t ω ∂μ = ∫ ω, (μ[X s * X t | ℱ s]) ω ∂μ :=
          (integral_condExp (ℱ.le s)).symm
      _ = ∫ ω, X s ω ^ 2 ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hpull, hc] with ω h1 h2
          rw [h1, Pi.mul_apply, h2, sq]
  have hexp : (fun ω ↦ (X t ω - X s ω) ^ 2) =
      fun ω ↦ (X t ω ^ 2 - 2 * (X s ω * X t ω)) + X s ω ^ 2 := funext fun ω ↦ by ring
  have i1 : Integrable (fun ω ↦ X t ω ^ 2 - 2 * (X s ω * X t ω)) μ :=
    hXt.integrable_sq.sub (hint.const_mul 2)
  have i2 : Integrable (fun ω ↦ 2 * (X s ω * X t ω)) μ := hint.const_mul 2
  have i3 : Integrable (fun ω ↦ X s ω ^ 2) μ := hXs.integrable_sq
  have i4 : Integrable (fun ω ↦ X t ω ^ 2) μ := hXt.integrable_sq
  rw [hexp, integral_add i1 i3, integral_sub i4 i2, integral_const_mul, hcross, ht, hs]
  ring

omit mΩ in
theorem mem_cutSet_sdiff {a b : ℝ≥0} {z : ℝ≥0 × Ω} :
    z ∈ cutSet b \ cutSet a ↔ z.1 ∈ Ioc a b := by
  change (z.1 ∈ Ioc 0 b ∧ z.2 ∈ univ) ∧ ¬ (z.1 ∈ Ioc 0 a ∧ z.2 ∈ univ) ↔ _
  constructor
  · rintro ⟨⟨⟨h0, hb⟩, -⟩, ha⟩
    exact ⟨lt_of_not_ge fun h ↦ ha ⟨⟨h0, h⟩, trivial⟩, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨⟨lt_of_le_of_lt zero_le ha, hb⟩, trivial⟩, fun h ↦ (not_le.mpr ha) h.1.2⟩

/-- The integrand's squared norm cut to (0,b] less that cut to (0,a] is its square integrated over
(a,b] × Ω. -/
theorem norm_cut_sq_sub (T : ℝ≥0) (f : Lp ℝ 2 (predMeasure ℱ μ T)) {a b : ℝ≥0} (hab : a ≤ b) :
    ‖cut μ T b f‖ ^ 2 - ‖cut μ T a f‖ ^ 2 =
      ∫ z in cutSet b \ cutSet a, f z ^ 2 ∂(predMeasure ℱ μ T) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hsub : cutSet (Ω := Ω) a ⊆ cutSet b := Set.prod_mono (Ioc_subset_Ioc_right hab) le_rfl
  rw [norm_cut_sq, norm_cut_sq, setIntegral_sdiff (measurableSet_cutSet ℱ a)
    (Lp.memLp f).integrable_sq.integrableOn hsub]

/-- **The integral stays constant where its integrand vanishes**: if the integrand vanishes at
almost every point of (t₀,t₁] × Ω, then almost surely the vector integral is constant on [t₀,t₁]
(the increment isometry gives each increment mean square zero; continuity, every time at once). -/
theorem itoVecCont_const_of_zero [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {t0 t1 : ℝ≥0} (h01 : t0 ≤ t1) (h1T : t1 ≤ T)
    (hz : ∀ᵐ z ∂(predMeasure ℱ μ T), z.1 ∈ Ioc t0 t1 → ∀ k, f k z = 0) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc t0 t1, itoVecCont B T f t ω = itoVecCont B T f t0 ω := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  set c : ℝ≥0 → ℝ≥0 := fun t ↦ max t0 (min t t1) with hcdef
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hct0 : ∀ t, t0 ≤ c t := fun t ↦ le_max_left _ _
  have hct1 : ∀ t, c t ≤ t1 := fun t ↦ max_le h01 (min_le_right _ _)
  have hpt : ∀ t, (fun ω ↦ itoVecCont B T f (c t) ω) =ᵐ[μ] fun ω ↦ itoVecCont B T f t0 ω := by
    intro t
    have hint := integral_sq_itoVecCont_sub hB T f (hct0 t) ((hct1 t).trans h1T)
    have hzero : ∑ k, ‖cut μ T (c t) (f k)‖ ^ 2 - ∑ k, ‖cut μ T t0 (f k)‖ ^ 2 = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [norm_cut_sq_sub T (f k) (hct0 t)]
      refine integral_eq_zero_of_ae ?_
      rw [EventuallyEq,
        ae_restrict_iff' ((measurableSet_cutSet ℱ _).diff (measurableSet_cutSet ℱ _))]
      filter_upwards [hz] with z hzk hmem
      have hI := mem_cutSet_sdiff.mp hmem
      rw [hzk ⟨hI.1, hI.2.trans (hct1 t)⟩ k]
      simp
    rw [hzero] at hint
    obtain ⟨h1, -⟩ := itoVecCont_sq hB T f ((hct1 t).trans h1T)
    obtain ⟨h0, -⟩ := itoVecCont_sq hB T f (h01.trans h1T)
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _)
      (h1.sub h0).integrable_sq).mp hint
    filter_upwards [hae] with ω hω
    have : (itoVecCont B T f (c t) ω - itoVecCont B T f t0 ω) ^ 2 = 0 := hω
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hcont := (itoVecCont_spec hB T f).1
  have hall := ae_forall_eq_of_continuous (X := fun t ω ↦ itoVecCont B T f (c t) ω)
    (Y := fun _ ω ↦ itoVecCont B T f t0 ω)
    (by filter_upwards [hcont] with ω hω using hω.comp hc)
    (Eventually.of_forall fun _ ↦ continuous_const) hpt
  filter_upwards [hall] with ω hω t ht
  have hct : c t = t := by
    simp only [hcdef, min_eq_left ht.2, max_eq_right ht.1]
  have := hω t
  simp only [hct] at this
  exact this

/-- **The integral cut to a predictable `[0, τ]`, for a deterministic time beyond `τ`.** If `[0, τ]`
is predictable (`τ` need not be a stopping time) and `q` is a time, then almost surely, if `τ ≤ q`,
the integral of the integrand cut to `[0, τ]` does not move after `q` within the horizon: the part
of that integrand after `q` vanishes on the path, so its integral does
(`itoVecCont_eq_zero_of_sqIntegral`), and the part up to `q` is the integral stopped at `q`
(`itoVecCont_stopSet`). -/
theorem itoVecCont_cut_after [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ : Ω → WithTop ℝ≥0}
    (hS : MeasurableSet[ℱ.predictable] (stopSet τ)) (q : ℝ≥0) :
    ∀ᵐ ω ∂μ, τ ω ≤ q → ∀ t ≤ T,
      itoVecCont B T (fun k ↦ restrictPred (stopSet τ) hS (f k)) t ω =
        itoVecCont B T (fun k ↦ restrictPred (stopSet τ) hS (f k)) (min t q) ω := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  set g : J → Lp ℝ 2 (predMeasure ℱ μ T) := fun k ↦ restrictPred (stopSet τ) hS (f k) with hgdef
  have hq : IsStoppingTime ℱ (fun _ : Ω ↦ (q : WithTop ℝ≥0)) := isStoppingTime_const ℱ _
  have hSq := measurableSet_stopSet hq
  set gq : J → Lp ℝ 2 (predMeasure ℱ μ T) := fun k ↦
    restrictPred (stopSet fun _ ↦ (q : WithTop ℝ≥0)) hSq (g k) with hgqdef
  -- the part after `q` is the integrand cut to `[0, τ]` and off `[0, q]`
  have hid : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ k,
      (g k - gq k) (s, ω) = (stopSet fun _ ↦ (q : WithTop ℝ≥0))ᶜ.indicator
        ((stopSet τ).indicator (f k)) (s, ω) := by
    refine ae_ae_of_ae_predMeasure (ℱ := ℱ)
      (P := fun z ↦ ∀ k, (g k - gq k) z = (stopSet fun _ ↦ (q : WithTop ℝ≥0))ᶜ.indicator
        ((stopSet τ).indicator (f k)) z) ?_ ?_
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦ (Lp.stronglyMeasurable (g k - gq k)).measurableSet_eq_fun
        (((Lp.stronglyMeasurable (f k)).indicator hS).indicator hSq.compl)
    · filter_upwards [ae_all_iff.mpr fun k ↦ Lp.coeFn_sub (g k) (gq k),
        ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM _ hS (f k),
        ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM _ hSq (g k)] with z h0 h1 h2 k
      have hgz : (g k) z = (stopSet τ).indicator (f k) z := h1 k
      rw [h0 k, Pi.sub_apply]
      change (g k) z - (indicatorCLM _ hSq (g k) : _ → ℝ) z = _
      rw [h2 k]
      by_cases hz : z ∈ stopSet fun _ ↦ (q : WithTop ℝ≥0)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem
          (show z ∉ (stopSet fun _ ↦ (q : WithTop ℝ≥0))ᶜ from not_not.mpr hz), sub_self]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem
          (show z ∈ (stopSet fun _ ↦ (q : WithTop ℝ≥0))ᶜ from hz), sub_zero, hgz]
  filter_upwards [hid, itoVecCont_eq_zero_of_sqIntegral hB (fun k ↦ g k - gq k),
    itoVecCont_sub hB T g gq, itoVecCont_stopSet hB T g hq] with ω hω hzero hsub hstop hτq t htT
  have hsq : sqIntegral T (fun z k ↦ (g k - gq k) z) ω = 0 := by
    have hz : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∑ k, ‖(g k - gq k) (s, ω)‖ₑ ^ 2 = 0 := by
      filter_upwards [hω] with s hs
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hs k]
      by_cases hsq : (s : WithTop ℝ≥0) ≤ q
      · rw [Set.indicator_of_notMem (show (s, ω) ∉ (stopSet fun _ ↦ (q : WithTop ℝ≥0))ᶜ from
          not_not.mpr hsq)]
        simp
      · have hsτ : ¬ (s : WithTop ℝ≥0) ≤ τ ω := fun h ↦ hsq (h.trans hτq)
        rw [Set.indicator_of_mem (show (s, ω) ∈ (stopSet fun _ ↦ (q : WithTop ℝ≥0))ᶜ from hsq),
          Set.indicator_of_notMem (show (s, ω) ∉ stopSet τ from hsτ)]
        simp
    unfold sqIntegral
    rw [lintegral_congr_ae hz]
    simp
  have h0 := hzero T le_rfl hsq t htT
  have e1 := hsub t
  have e2 := hstop t
  have h0' : itoVecCont B T (g - gq) t ω = 0 := h0
  rw [h0', e2] at e1
  by_cases htq : t ≤ q
  · rw [min_eq_left htq]
  · have hqt : ((fun _ : Ω ↦ (q : WithTop ℝ≥0)) ω) ≤ (t : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.mpr (le_of_not_ge htq)
    rw [stoppedProcess_eq_of_ge (τ := fun _ : Ω ↦ (q : WithTop ℝ≥0)) (ω := ω) hqt] at e1
    rw [min_eq_right (le_of_not_ge htq)]
    change itoVecCont B T g t ω - itoVecCont B T g q ω = 0 at e1
    linarith

/-- **The integral cut to a predictable `[0, τ]`**: almost surely it is the integral up to `τ`, and
from any time at or beyond `τ` it does not move within the horizon. The complement's part vanishes
up to `τ` path by path; beyond `τ` the cut integral is constant after every rational time beyond `τ`
(`itoVecCont_cut_after`), so, by continuity, after `τ`'s every upper bound. -/
theorem itoVecCont_cut [Fintype J] [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B)
    (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {τ : Ω → WithTop ℝ≥0}
    (hS : MeasurableSet[ℱ.predictable] (stopSet τ)) :
    ∀ᵐ ω ∂μ, (∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
        itoVecCont B T (fun k ↦ restrictPred (stopSet τ) hS (f k)) t ω = itoVecCont B T f t ω) ∧
      ∀ u : ℝ≥0, τ ω ≤ u → ∀ t : ℝ≥0, u ≤ t → t ≤ T →
        itoVecCont B T (fun k ↦ restrictPred (stopSet τ) hS (f k)) t ω =
          itoVecCont B T (fun k ↦ restrictPred (stopSet τ) hS (f k)) u ω := by
  set g : J → Lp ℝ 2 (predMeasure ℱ μ T) := fun k ↦ restrictPred (stopSet τ) hS (f k) with hgdef
  set gN : J → Lp ℝ 2 (predMeasure ℱ μ T) := fun k ↦ restrictPred (stopSet τ)ᶜ hS.compl (f k)
  have hsplit : (fun k ↦ g k + gN k) = f := funext fun k ↦ by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (g k) (gN k), coeFn_indicatorCLM _ hS (f k),
      coeFn_indicatorCLM _ hS.compl (f k)] with z h0 h1 h2
    rw [h0, Pi.add_apply]
    change (indicatorCLM _ hS (f k) : _ → ℝ) z + (indicatorCLM _ hS.compl (f k) : _ → ℝ) z = _
    rw [h1, h2, Set.indicator_self_add_compl_apply]
  have hgN : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ k,
      gN k (s, ω) = (stopSet τ)ᶜ.indicator (f k) (s, ω) := by
    refine ae_ae_of_ae_predMeasure (ℱ := ℱ)
      (P := fun z ↦ ∀ k, gN k z = (stopSet τ)ᶜ.indicator (f k) z) ?_ ?_
    · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦ (Lp.stronglyMeasurable (gN k)).measurableSet_eq_fun
        ((Lp.stronglyMeasurable (f k)).indicator hS.compl)
    · filter_upwards [ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM _ hS.compl (f k)] with z h k
      exact h k
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂μ, τ ω ≤ (((q : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0) → ∀ t ≤ T,
      itoVecCont B T g t ω = itoVecCont B T g (min t (q : ℝ).toNNReal) ω := fun q ↦
    itoVecCont_cut_after hB T f hS _
  filter_upwards [itoVecCont_add hB T g gN, itoVecCont_eq_zero_of_sqIntegral hB gN, hgN,
    ae_all_iff.mpr hrat, (itoVecCont_spec hB T g).1] with ω hadd hzero hgN' hω hcont
  refine ⟨fun t ht ↦ ?_, fun u hu t hut htT ↦ ?_⟩
  · -- up to `τ`, the complement's part vanishes
    have hsubI : Ioc 0 (min t T) ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_right t T)
    have hsq : sqIntegral (min t T) (fun z k ↦ gN k z) ω = 0 := by
      have hz : ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 (min t T))), ∑ k, ‖gN k (s, ω)‖ₑ ^ 2 = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubI hgN',
          ae_restrict_mem measurableSet_Ioc] with s hs hsI
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hin : (s, ω) ∈ stopSet τ :=
          (WithTop.coe_le_coe.mpr (hsI.2.trans (min_le_left t T))).trans ht
        rw [hs k, Set.indicator_of_notMem (not_not.mpr hin)]
        simp
      unfold sqIntegral
      rw [lintegral_congr_ae hz]
      simp
    have hN := hzero (min t T) (min_le_right t T) hsq (min t T) le_rfl
    rw [itoVecCont_min] at hN
    have e := hadd t
    rw [hsplit, hN, add_zero] at e
    exact e.symm
  · -- beyond `τ`: rationals decreasing to `u`
    have hseq : ∀ m : ℕ, ∃ q : ℚ, (u : ℝ) < q ∧ (q : ℝ) < u + 1 / ((m : ℝ) + 1) := fun m ↦
      exists_rat_btwn (by have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                          linarith)
    choose q hq1 hq2 using hseq
    set v : ℕ → ℝ≥0 := fun m ↦ ((q m : ℚ) : ℝ).toNNReal with hv
    have huv : ∀ m, u ≤ v m := fun m ↦ Real.le_toNNReal_iff_coe_le (u.coe_nonneg.trans (hq1 m).le)
      |>.mpr (hq1 m).le
    have hvlim : Tendsto v atTop (𝓝 u) := by
      have hr : Tendsto (fun m : ℕ ↦ ((q m : ℚ) : ℝ)) atTop (𝓝 (u : ℝ)) := by
        have hup : Tendsto (fun m : ℕ ↦ (u : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (u : ℝ)) := by
          simpa using
            (tendsto_const_nhds (x := (u : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
          (fun m ↦ (hq1 m).le) (fun m ↦ (hq2 m).le)
      have := (continuous_real_toNNReal.tendsto _).comp hr
      rw [Real.toNNReal_coe] at this
      exact this
    have hconst : ∀ m, itoVecCont B T g t ω = itoVecCont B T g (min t (v m)) ω := fun m ↦
      hω (q m) (hu.trans (WithTop.coe_le_coe.mpr (huv m))) t htT
    have hlim : Tendsto (fun m ↦ itoVecCont B T g (min t (v m)) ω) atTop
        (𝓝 (itoVecCont B T g (min t u) ω)) :=
      (hcont.tendsto _).comp ((continuous_const.min continuous_id).tendsto u |>.comp hvlim)
    rw [min_eq_right hut] at hlim
    have hc : Tendsto (fun m ↦ itoVecCont B T g (min t (v m)) ω) atTop
        (𝓝 (itoVecCont B T g t ω)) := by
      simp_rw [← hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hc hlim

/-- **The integrand vanishes where the integral moves at most linearly up to a predictable time**:
for `τ` whose interval `[0, τ]` is predictable (not necessarily a stopping time), if almost surely
the vector integral changes by at most K(t−s) between any t₀ ≤ s ≤ t ≤ t₁ with t ≤ τ, then the
integrand vanishes at almost every point (s,ω) with s ∈ (t₀,t₁] and s ≤ τ(ω). The integral of the
integrand cut to `[0, τ]` is the integral up to `τ` and constant after it (`itoVecCont_cut`), so it
moves at most linearly on all of [t₀,t₁]; its increments then have mean square at most K²(t−s)², and
the cut integrand's squared norm up to t, whose increments these are, does not grow on [t₀,t₁]. -/
theorem zero_of_pred_lipschitz [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) (T : ℝ≥0) (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {τ : Ω → WithTop ℝ≥0} (hS : MeasurableSet[ℱ.predictable] (stopSet τ)) {t0 t1 : ℝ≥0}
    (h01 : t0 ≤ t1) (h1T : t1 ≤ T) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, t0 ≤ s → s ≤ t → t ≤ t1 → (t : WithTop ℝ≥0) ≤ τ ω →
      |itoVecCont B T f t ω - itoVecCont B T f s ω| ≤ K * (t - s)) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), z.1 ∈ Ioc t0 t1 → (z.1 : WithTop ℝ≥0) ≤ τ z.2 →
      ∀ k, f k z = 0 := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  set g : J → Lp ℝ 2 (predMeasure ℱ μ T) := fun k ↦ restrictPred (stopSet τ) hS (f k) with hgdef
  have hcut := itoVecCont_cut hB T f hS
  -- the cut integral moves at most linearly on [t₀,t₁]
  have hpath : ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, t0 ≤ s → s ≤ t → t ≤ t1 →
      |itoVecCont B T g t ω - itoVecCont B T g s ω| ≤ K * (t - s) := by
    filter_upwards [hcut, hK] with ω hω hK' s t hs hst ht
    have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hst)
    by_cases hτs : τ ω ≤ s
    · rw [hω.2 s hτs t hst (ht.trans h1T), sub_self, abs_zero]
      exact mul_nonneg hK0 hts
    · have hsτ : (s : WithTop ℝ≥0) ≤ τ ω := (lt_of_not_ge hτs).le
      by_cases htτ : (t : WithTop ℝ≥0) ≤ τ ω
      · rw [hω.1 t htτ, hω.1 s hsτ]
        exact hK' s t hs hst ht htτ
      · have hτt : τ ω < t := lt_of_not_ge htτ
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hτt)
        have hsu : s ≤ u := WithTop.coe_le_coe.mp (hu ▸ hsτ)
        have hut : u ≤ t := WithTop.coe_le_coe.mp (hu ▸ hτt.le)
        rw [hω.2 u (le_of_eq hu.symm) t hut (ht.trans h1T), hω.1 u (le_of_eq hu), hω.1 s hsτ]
        refine (hK' s u hs hsu (hut.trans ht) (le_of_eq hu)).trans ?_
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (by exact_mod_cast hut) _) hK0
  -- the mean squares of its increments
  set Φ : ℝ → ℝ := fun r ↦ ∑ k, ‖cut μ T r.toNNReal (g k)‖ ^ 2 with hΦ
  have hinc : ∀ s t : ℝ, (t0 : ℝ) ≤ s → s ≤ t → t ≤ t1 → Φ t - Φ s ≤ K ^ 2 * (t - s) ^ 2 := by
    intro s t hs hst ht
    have hs0 : 0 ≤ s := t0.coe_nonneg.trans hs
    have hst' : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
    have htT : t.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr ht).trans h1T
    rw [hΦ, ← integral_sq_itoVecCont_sub hB T g hst' htT]
    obtain ⟨h1, -⟩ := itoVecCont_sq hB T g htT
    obtain ⟨h0, -⟩ := itoVecCont_sq hB T g (hst'.trans htT)
    calc ∫ ω, (itoVecCont B T g t.toNNReal ω - itoVecCont B T g s.toNNReal ω) ^ 2 ∂μ
        ≤ ∫ _ω, (K * (t - s)) ^ 2 ∂μ := by
          refine integral_mono_ae (h1.sub h0).integrable_sq (integrable_const _) ?_
          filter_upwards [hpath] with ω hω
          have h := hω s.toNNReal t.toNNReal (Real.le_toNNReal_iff_coe_le hs0 |>.mpr hs) hst'
            (Real.toNNReal_le_iff_le_coe.mpr ht)
          rw [Real.coe_toNNReal _ (hs0.trans hst), Real.coe_toNNReal _ hs0] at h
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = K ^ 2 * (t - s) ^ 2 := by rw [integral_const]; simp; ring
  have hle := le_of_sq_increments (Φ := Φ) (by exact_mod_cast h01) hinc
  -- so each cut integrand's square integrates to zero over (t₀,t₁] × Ω
  have hzero : ∀ k, ∫ z in cutSet t1 \ cutSet t0, g k z ^ 2 ∂(predMeasure ℱ μ T) = 0 := by
    have e1 : Φ (t1 : ℝ) = ∑ k, ‖cut μ T t1 (g k)‖ ^ 2 := by
      change ∑ k, ‖cut μ T (t1 : ℝ).toNNReal (g k)‖ ^ 2 = _
      rw [Real.toNNReal_coe]
    have e0 : Φ (t0 : ℝ) = ∑ k, ‖cut μ T t0 (g k)‖ ^ 2 := by
      change ∑ k, ‖cut μ T (t0 : ℝ).toNNReal (g k)‖ ^ 2 = _
      rw [Real.toNNReal_coe]
    have hsum : ∑ k, ∫ z in cutSet t1 \ cutSet t0, g k z ^ 2 ∂(predMeasure ℱ μ T) ≤ 0 := by
      simp_rw [← norm_cut_sq_sub T _ h01]
      rw [Finset.sum_sub_distrib]
      linarith
    have hnn : ∀ k, 0 ≤ ∫ z in cutSet t1 \ cutSet t0, g k z ^ 2 ∂(predMeasure ℱ μ T) :=
      fun k ↦ setIntegral_nonneg ((measurableSet_cutSet ℱ _).diff (measurableSet_cutSet ℱ _))
        fun z _ ↦ sq_nonneg _
    intro k
    exact le_antisymm ((Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ k)).trans hsum)
      (hnn k)
  have hS' : MeasurableSet (cutSet (Ω := Ω) t1 \ cutSet t0) :=
    (measurableSet_cutSet ℱ _).diff (measurableSet_cutSet ℱ _)
  have hae : ∀ k, ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ cutSet t1 \ cutSet t0 → g k z = 0 := by
    intro k
    have h := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z ↦ sq_nonneg _)
      (Lp.memLp (g k)).integrable_sq.integrableOn).mp (hzero k)
    rw [EventuallyEq, ae_restrict_iff' hS'] at h
    filter_upwards [h] with z hz hmem
    exact pow_eq_zero_iff two_ne_zero |>.mp (hz hmem)
  filter_upwards [ae_all_iff.mpr hae,
    ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM (stopSet τ) hS (f k)] with z hz hind hI hτz k
  have h := hz k (mem_cutSet_sdiff.mpr hI)
  rw [hgdef] at h
  change (indicatorCLM (stopSet τ) hS (f k) : _ → ℝ) z = 0 at h
  rw [hind k, Set.indicator_of_mem (show z ∈ stopSet τ from hτz)] at h
  exact h

end ItoFiltration

/-! ### The value contrast on the mind's own noise -/

section own

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- A coordinate's complete drift along a global run, at a time `r ≥ 0` where the run's state lies
within `R` and its input within `U`, is at most the box bound. -/
theorem global_drift_bound (G : PhysicalGlobalData N n T Λ) {U R : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R)
    {r : ℝ} (hr : 0 ≤ r) (hin : ‖G.input r‖ ≤ U) (hs : ‖G.state r‖ ≤ R)
    (c : CoordinateIndex (Fin N) n T Λ) :
    |assembledDrift G.data (G.input r) (G.pulse r) (G.state r) c| ≤
      fullBoxDriftBound G.data G.regular U R := by
  have hrH : r ∈ Icc 0 ((r.toNNReal : ℝ≥0) : ℝ) := ⟨hr, by rw [Real.coe_toNNReal _ hr]⟩
  have hun : 0 ≤ G.input r := by
    rw [physicalGlobal_input_eq G r.toNNReal r hrH]
    simpa only [PhysicalWorld.input, max_eq_left hr] using
      (G.toFinite r.toNNReal).world.nonnegative _
        ((G.toFinite r.toNNReal).coupledHistory false).property r hrH
  have hqb : ∀ i, G.pulse r i ∈ ({0, 1} : Set ℝ) := fun i ↦ by
    rw [physicalGlobal_pulse_eq G r.toNNReal r hrH i]
    exact historyPulse_binary _ _ _ i
  have hsr : ∀ i, 0 ≤ mindTrace (G.state r) i := fun i l ↦ (G.realPath r).property.2 i l
  have hb := physicalDrift_box_bound G.data G.regular hU hR (G.input r) (G.pulse r) (G.state r)
    hin (binary_array_norm _ hqb) hs hun hqb hsr
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ c).trans hb

end own

/-- A property of almost every nonnegative time holds at almost every real time from zero. -/
theorem ae_real_of_timeMeasure {P : ℝ≥0 → Prop} (h : ∀ᵐ s ∂timeMeasure, P s) :
    ∀ᵐ x : ℝ, 0 ≤ x → P x.toNNReal := by
  rw [ae_iff] at h ⊢
  have he := MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe
  have h0 : volume (((↑) : ℝ≥0 → ℝ) '' {s | ¬ P s}) = 0 := by
    rw [← he.comap_apply]
    exact h
  refine measure_mono_null (fun x hx ↦ ?_) h0
  simp only [Set.mem_ofPred_eq, not_imp] at hx
  exact ⟨x.toNNReal, hx.2, Real.coe_toNNReal _ hx.1⟩

namespace StateExperiment

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]
  [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- **Where the mind's own loading contrast vanishes, the run's driver contrast is constant.** For
two coordinates and t₀ ≤ t₁ within the horizon: if almost surely the contrast of the mind's own
loading of the two rows vanishes at almost every time of (t₀,t₁], then almost surely the contrast of
the driver of the run on the mind's own noise is constant on [t₀,t₁]. At each truncation level, the
integrand of the level's driver contrast cut to `[0, exit]` is the own loading contrast there
(`own_ident`), so it vanishes on (t₀,t₁] and its integral is constant (`itoVecCont_const_of_zero`);
up to the exit that integral is the level's driver contrast (`itoVecCont_cut`), which is the run's
on a draw whose level exit is beyond the horizon. -/
theorem own_driver_const (ci cj : CoordinateIndex (Fin N) n T Λ) {t0 t1 : ℝ≥0} (h01 : t0 ≤ t1)
    (h1H : t1 ≤ E.horizon)
    (hload : ∀ᵐ z ∂E.ground.μ, ∀ᵐ s ∂timeMeasure, s ∈ Ioc t0 t1 → ∀ k,
      E.ownLoading z s ci k - E.ownLoading z s cj k = 0) :
    ∀ᵐ z ∂E.ground.μ, ∀ t ∈ Icc t0 t1,
      (E.own.data.toPhysicalNoiseData.globalData z).driver t ci -
          (E.own.data.toPhysicalNoiseData.globalData z).driver t cj =
        (E.own.data.toPhysicalNoiseData.globalData z).driver t0 ci -
          (E.own.data.toPhysicalNoiseData.globalData z).driver t0 cj := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  have hlev : ∀ m : ℕ, ∀ᵐ z ∂E.ground.μ,
      (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level m).ownExit z → ∀ t ∈ Icc t0 t1,
        (E.level m).toNoise.noise.driverPath t z ci -
            (E.level m).toNoise.noise.driverPath t z cj =
          (E.level m).toNoise.noise.driverPath t0 z ci -
            (E.level m).toNoise.noise.driverPath t0 z cj := by
    intro m
    have : IsProbabilityMeasure (E.level m).toNoise.ground.μ := E.ground.probability
    set SN := (E.level m).toNoise.noise with hSN
    set ℱ := E.ground.filtration with hℱ
    set τ := (E.bridge.level m).ownExit with hτ
    have hS : MeasurableSet[ℱ.predictable] (ItoFiltration.stopSet τ) :=
      (E.bridge.level m).measurableSet_stopSet_ownExit
    set f := SN.coeff.ampLp SN.stateLp ci - SN.coeff.ampLp SN.stateLp cj with hf
    set g := fun k ↦ ItoFiltration.restrictPred (ItoFiltration.stopSet τ) hS (f k) with hg
    set Γ := fun (p : ℝ≥0 × Ω) (k : J) ↦ SN.coeff.amp p (SN.state p.1 p.2) ci k -
      SN.coeff.amp p (SN.state p.1 p.2) cj k with hΓ
    -- the level's loading contrast is predictable, and is the integrand's contrast
    have hZp : StronglyMeasurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ SN.state p.1 p.2 :=
      StronglyAdapted.isStronglyPredictable_of_leftContinuous SN.state_spec.1.2.1
        fun ω _ ↦ (SN.state_spec.1.1 ω).continuousWithinAt
    have hΓm : ∀ k, StronglyMeasurable[ℱ.predictable] fun p ↦ Γ p k := fun k ↦
      (SN.coeff.stronglyMeasurable_amp hZp.measurable ci k).sub
        (SN.coeff.stronglyMeasurable_amp hZp.measurable cj k)
    have hcoe : ∀ᵐ p ∂(ItoFiltration.predMeasure ℱ E.ground.μ SN.horizon),
        ∀ k, f k p = Γ p k := by
      filter_upwards [ae_all_iff.mpr fun k ↦ Lp.coeFn_sub (SN.coeff.ampLp SN.stateLp ci k)
          (SN.coeff.ampLp SN.stateLp cj k),
        ae_all_iff.mpr fun k ↦ SN.coeff.coeFn_ampLp SN.stateLp ci k,
        ae_all_iff.mpr fun k ↦ SN.coeff.coeFn_ampLp SN.stateLp cj k,
        SN.memLp_state.coeFn_toLp] with p h0 h1 h2 h3 k
      change (SN.coeff.ampLp SN.stateLp ci k - SN.coeff.ampLp SN.stateLp cj k) p = _
      rw [h0 k, Pi.sub_apply, h1 k, h2 k]
      change SN.coeff.amp p (SN.memLp_state.toLp _ p) ci k -
        SN.coeff.amp p (SN.memLp_state.toLp _ p) cj k = _
      rw [h3]
    -- up to the exit and the horizon the level's loading is the mind's own
    have hown : ∀ᵐ z ∂E.ground.μ, ∀ᵐ s ∂timeMeasure, s ∈ Ioc t0 t1 →
        (s : WithTop ℝ≥0) ∈ Iic (τ z) → ∀ k, Γ (s, z) k = 0 := by
      filter_upwards [E.own_ident, hload] with z hid hz
      filter_upwards [(hid.2 m).2, hz] with s hs1 hs2 hsI hsτ k
      have hs0 : 0 < s := lt_of_le_of_lt zero_le hsI.1
      have e := hs1 hs0 (hsI.2.trans h1H) hsτ
      have e' : SN.coeff.amp (s, z) (SN.state s z) = E.ownLoading z s := e
      change SN.coeff.amp (s, z) (SN.state s z) ci k - SN.coeff.amp (s, z) (SN.state s z) cj k = 0
      rw [e']
      exact hs2 hsI k
    have hIoc : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ∈ Ioc t0 t1} := by
      have h := measurableSet_predictable_Ioc_prod (𝓕 := ℱ) t0 t1 (MeasurableSet.univ (α := Ω))
      convert h using 1
      ext p
      simp
    have hset : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ∈ Ioc t0 t1 →
        (p.1 : WithTop ℝ≥0) ∈ Iic (τ p.2) → ∀ k, Γ p k = 0} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have he : {p : ℝ≥0 × Ω | p.1 ∈ Ioc t0 t1 → (p.1 : WithTop ℝ≥0) ∈ Iic (τ p.2) →
          ∀ k, Γ p k = 0} = {p : ℝ≥0 × Ω | p.1 ∈ Ioc t0 t1}ᶜ ∪
            ((ItoFiltration.stopSet τ)ᶜ ∪ ⋂ k, {p | Γ p k = 0}) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_iInter,
          ItoFiltration.stopSet, Set.mem_Iic]
        tauto
      rw [he]
      exact hIoc.compl.union (hS.compl.union (MeasurableSet.iInter fun k ↦
        measurableSet_eq_fun (hΓm k).measurable measurable_const))
    have hpred := ItoFiltration.ae_predMeasure_of_ae_ae (T := SN.horizon) hset hown
    -- so the integrand cut to the exit vanishes on (t₀,t₁]
    have hz : ∀ᵐ p ∂(ItoFiltration.predMeasure ℱ E.ground.μ SN.horizon),
        p.1 ∈ Ioc t0 t1 → ∀ k, g k p = 0 := by
      filter_upwards [hpred, hcoe,
        ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM (ItoFiltration.stopSet τ) hS (f k)]
        with p h1 h2 h3 hp k
      have hgk : g k p = (ItoFiltration.stopSet τ).indicator (f k) p := h3 k
      rw [hgk]
      by_cases hpτ : p ∈ ItoFiltration.stopSet τ
      · rw [Set.indicator_of_mem hpτ, h2 k]
        exact h1 hp hpτ k
      · rw [Set.indicator_of_notMem hpτ]
    have hconst := ItoFiltration.itoVecCont_const_of_zero SN.brownian SN.horizon g h01 h1H hz
    filter_upwards [hconst, ItoFiltration.itoVecCont_cut SN.brownian SN.horizon f hS,
      SN.driverPath_ae, ItoFiltration.itoVecCont_sub SN.brownian SN.horizon
        (SN.coeff.ampLp SN.stateLp ci) (SN.coeff.ampLp SN.stateLp cj)]
      with z hc hcut hd hsub hzH t ht
    have htτ : (t : WithTop ℝ≥0) ≤ τ z := (WithTop.coe_le_coe.mpr (ht.2.trans h1H)).trans hzH
    have ht0τ : (t0 : WithTop ℝ≥0) ≤ τ z :=
      (WithTop.coe_le_coe.mpr (h01.trans h1H)).trans hzH
    rw [hd t ci, hd t cj, hd t0 ci, hd t0 cj, hsub t, hsub t0, ← hcut.1 t htτ,
      ← hcut.1 t0 ht0τ]
    exact hc t ht
  filter_upwards [E.own_ident, E.ownPath_ae_level, ae_all_iff.mpr hlev] with z hid hlv hl t ht
  obtain ⟨m, hm⟩ := hlv
  have hd : ∀ s : ℝ≥0, s ≤ E.horizon → ∀ c,
      (E.own.data.toPhysicalNoiseData.globalData z).driver s c =
        (E.level m).toNoise.noise.driverPath s z c := fun s hs ↦
    ((hid.2 m).1 s hs ((WithTop.coe_le_coe.mpr hs).trans hm)).2.2.2
  rw [hd t (ht.2.trans h1H), hd t (ht.2.trans h1H), hd t0 (h01.trans h1H),
    hd t0 (h01.trans h1H)]
  exact hl m hm t ht

/-- **Where the run's contrast is constant, the mind's own loading contrast vanishes.** For two
unreflected coordinates and t₀ ≤ t₁ within the horizon: if almost surely the contrast of the run on
the mind's own noise is constant on [t₀,t₁], then almost surely the contrast of the mind's own
loading of the two rows vanishes at almost every time of (t₀,t₁]. At each truncation level, up to
its exit, the level's driver contrast is the run's, which moves by minus the drift contrast's
integral, and the drift is bounded there by the box bound at the level's radius and clamp
(`global_drift_bound`); so the level's integrand vanishes up to the exit
(`zero_of_pred_lipschitz`), and it is the own loading on a draw whose level exit is beyond the
horizon. -/
theorem own_loading_zero (ci cj : CoordinateIndex (Fin N) n T Λ)
    (hci : mindFloor ci = false) (hcj : mindFloor cj = false) {t0 t1 : ℝ≥0} (h01 : t0 ≤ t1)
    (h1H : t1 ≤ E.horizon)
    (hconst : ∀ᵐ z ∂E.ground.μ, ∀ s ∈ Icc (t0 : ℝ) t1,
      (E.own.data.toPhysicalNoiseData.globalData z).state s ci -
          (E.own.data.toPhysicalNoiseData.globalData z).state s cj =
        (E.own.data.toPhysicalNoiseData.globalData z).state t0 ci -
          (E.own.data.toPhysicalNoiseData.globalData z).state t0 cj) :
    ∀ᵐ z ∂E.ground.μ, ∀ᵐ s ∂timeMeasure, s ∈ Ioc t0 t1 → ∀ k,
      E.ownLoading z s ci k - E.ownLoading z s cj k = 0 := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  set P := E.own.data.toPhysicalNoiseData with hP
  have hlev : ∀ m : ℕ, ∀ᵐ z ∂E.ground.μ,
      (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level m).ownExit z →
      ∀ᵐ s ∂timeMeasure, s ∈ Ioc t0 t1 → ∀ k,
        E.ownLoading z s ci k - E.ownLoading z s cj k = 0 := by
    intro m
    have : IsProbabilityMeasure (E.level m).toNoise.ground.μ := E.ground.probability
    set SN := (E.level m).toNoise.noise with hSN
    set ℱ := E.ground.filtration with hℱ
    set τ := (E.bridge.level m).ownExit with hτ
    have hS : MeasurableSet[ℱ.predictable] (ItoFiltration.stopSet τ) :=
      (E.bridge.level m).measurableSet_stopSet_ownExit
    set f := SN.coeff.ampLp SN.stateLp ci - SN.coeff.ampLp SN.stateLp cj with hf
    set Γ := fun (p : ℝ≥0 × Ω) (k : J) ↦ SN.coeff.amp p (SN.state p.1 p.2) ci k -
      SN.coeff.amp p (SN.state p.1 p.2) cj k with hΓ
    have hZp : StronglyMeasurable[ℱ.predictable] fun p : ℝ≥0 × Ω ↦ SN.state p.1 p.2 :=
      StronglyAdapted.isStronglyPredictable_of_leftContinuous SN.state_spec.1.2.1
        fun ω _ ↦ (SN.state_spec.1.1 ω).continuousWithinAt
    have hΓm : ∀ k, StronglyMeasurable[ℱ.predictable] fun p ↦ Γ p k := fun k ↦
      (SN.coeff.stronglyMeasurable_amp hZp.measurable ci k).sub
        (SN.coeff.stronglyMeasurable_amp hZp.measurable cj k)
    have hcoe : ∀ᵐ p ∂(ItoFiltration.predMeasure ℱ E.ground.μ SN.horizon),
        ∀ k, f k p = Γ p k := by
      filter_upwards [ae_all_iff.mpr fun k ↦ Lp.coeFn_sub (SN.coeff.ampLp SN.stateLp ci k)
          (SN.coeff.ampLp SN.stateLp cj k),
        ae_all_iff.mpr fun k ↦ SN.coeff.coeFn_ampLp SN.stateLp ci k,
        ae_all_iff.mpr fun k ↦ SN.coeff.coeFn_ampLp SN.stateLp cj k,
        SN.memLp_state.coeFn_toLp] with p h0 h1 h2 h3 k
      change (SN.coeff.ampLp SN.stateLp ci k - SN.coeff.ampLp SN.stateLp cj k) p = _
      rw [h0 k, Pi.sub_apply, h1 k, h2 k]
      change SN.coeff.amp p (SN.memLp_state.toLp _ p) ci k -
        SN.coeff.amp p (SN.memLp_state.toLp _ p) cj k = _
      rw [h3]
    set R : ℝ := ((E.bridge.level m).radius : ℝ) with hR
    set U : ℝ := ((E.bridge.level m).inputBound : ℝ) with hU
    set K0 := fullBoxDriftBound P.data P.regular U R with hK0def
    have hK0 : 0 ≤ K0 := fullBoxDriftBound_nonneg _ _ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    -- up to the exit, the level's driver contrast moves at most linearly
    have hK : ∀ᵐ z ∂E.ground.μ, ∀ s t : ℝ≥0, t0 ≤ s → s ≤ t → t ≤ t1 →
        (t : WithTop ℝ≥0) ≤ τ z →
        |ItoFiltration.itoVecCont SN.sources SN.horizon f t z -
            ItoFiltration.itoVecCont SN.sources SN.horizon f s z| ≤ 2 * K0 * (t - s) := by
      filter_upwards [hconst, E.own_ident, SN.driverPath_ae,
        ItoFiltration.itoVecCont_sub SN.brownian SN.horizon (SN.coeff.ampLp SN.stateLp ci)
          (SN.coeff.ampLp SN.stateLp cj)] with z hz hid hd hsub s t hs hst ht htτ
      set G := P.globalData z with hG
      have hsτ : (s : WithTop ℝ≥0) ≤ τ z := (WithTop.coe_le_coe.mpr hst).trans htτ
      have htH : t ≤ E.horizon := ht.trans h1H
      have hsH : s ≤ E.horizon := hst.trans htH
      have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
      have hdt := ((hid.2 m).1 t htH htτ).2.2.2
      have hds := ((hid.2 m).1 s hsH hsτ).2.2.2
      -- the level's driver contrast is the run's
      have eM : ItoFiltration.itoVecCont SN.sources SN.horizon f t z -
          ItoFiltration.itoVecCont SN.sources SN.horizon f s z =
          (G.driver t ci - G.driver t cj) - (G.driver s ci - G.driver s cj) := by
        rw [hdt ci, hdt cj, hds ci, hds cj, hd t ci, hd t cj, hd s ci, hd s cj, hsub t, hsub s]
      -- the run's contrast is constant, so its driver contrast moves by minus the drift's
      have hint : ∀ c, IntervalIntegrable
          (fun r ↦ assembledDrift G.data (G.input r) (G.pulse r) (G.state r) c) volume s t :=
        fun c ↦ physicalGlobal_drift_coordinate_integrable G c s.coe_nonneg hst'
      have hi := physicalGlobal_increment G ci hci s.coe_nonneg hst'
      have hj := physicalGlobal_increment G cj hcj s.coe_nonneg hst'
      rw [Real.toNNReal_coe, Real.toNNReal_coe] at hi hj
      have hcs := hz s ⟨by exact_mod_cast hs, by exact_mod_cast hst.trans ht⟩
      have hct := hz t ⟨by exact_mod_cast hs.trans hst, by exact_mod_cast ht⟩
      have e : (G.driver t ci - G.driver t cj) - (G.driver s ci - G.driver s cj) =
          -∫ r in (s : ℝ)..t, (assembledDrift G.data (G.input r) (G.pulse r) (G.state r) ci -
            assembledDrift G.data (G.input r) (G.pulse r) (G.state r) cj) := by
        rw [intervalIntegral.integral_sub (hint ci) (hint cj)]
        linarith
      rw [eM, e, abs_neg]
      -- the drift contrast is bounded below the exit
      have hb : ∀ᵐ r, r ∈ Set.uIoc (s : ℝ) t →
          ‖assembledDrift G.data (G.input r) (G.pulse r) (G.state r) ci -
            assembledDrift G.data (G.input r) (G.pulse r) (G.state r) cj‖ ≤ 2 * K0 := by
        filter_upwards [ae_real_of_timeMeasure ((E.bridge.level m).ae_input_le_of_le_clampExit z)]
          with r hr hrI
        rw [uIoc_of_le hst'] at hrI
        have hr0 : 0 < r := lt_of_le_of_lt s.coe_nonneg hrI.1
        have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hrI.2
        have hrτ : (r.toNNReal : WithTop ℝ≥0) ≤ τ z := (WithTop.coe_le_coe.mpr hrt).trans htτ
        obtain ⟨-, hpath, hinp, -⟩ := (hid.2 m).1 r.toNNReal (hrt.trans htH) hrτ
        have hstate : G.state r = (E.bridge.level m).finalStage.state r.toNNReal z := by
          rw [← hpath]
          simp only [PhysicalGlobalData.state, PhysicalGlobalData.realPath, ContinuousMap.coe_mk]
        have hnorm : ‖G.state r‖ ≤ R := by
          rw [hstate]
          exact norm_le_of_le_exitTime ((E.bridge.level m).finalStage.cont z)
            (Real.toNNReal_pos.mpr hr0) (hrτ.trans (min_le_left _ _))
        have hinput : ‖G.input r‖ ≤ U := by
          have e1 : G.input r = strictPastInput E.world.world (r.toNNReal : ℝ)
              ((E.bridge.level m).finalStage.records z false) z := by
            rw [← hinp, Real.coe_toNNReal _ hr0.le]
          rw [e1]
          exact hr hr0.le (hrτ.trans (min_le_right _ _))
        have h1 := global_drift_bound G (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hr0.le
          hinput hnorm ci
        have h2 := global_drift_bound G (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hr0.le
          hinput hnorm cj
        rw [Real.norm_eq_abs]
        calc _ ≤ |assembledDrift G.data (G.input r) (G.pulse r) (G.state r) ci| +
              |assembledDrift G.data (G.input r) (G.pulse r) (G.state r) cj| := abs_sub _ _
          _ ≤ K0 + K0 := add_le_add h1 h2
          _ = 2 * K0 := by ring
      have := intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst')] at this
      exact this
    have hzero := ItoFiltration.zero_of_pred_lipschitz SN.brownian SN.horizon f hS h01 h1H
      (by positivity) hK
    -- read on the paths
    have hIoc : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ∈ Ioc t0 t1} := by
      have h := measurableSet_predictable_Ioc_prod (𝓕 := ℱ) t0 t1 (MeasurableSet.univ (α := Ω))
      convert h using 1
      ext p
      simp
    have hset : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.1 ∈ Ioc t0 t1 →
        (p.1 : WithTop ℝ≥0) ≤ τ p.2 → ∀ k, f k p = 0} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have he : {p : ℝ≥0 × Ω | p.1 ∈ Ioc t0 t1 → (p.1 : WithTop ℝ≥0) ≤ τ p.2 →
          ∀ k, f k p = 0} = {p : ℝ≥0 × Ω | p.1 ∈ Ioc t0 t1}ᶜ ∪
            ((ItoFiltration.stopSet τ)ᶜ ∪ ⋂ k, {p | f k p = 0}) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_iInter,
          ItoFiltration.stopSet]
        tauto
      rw [he]
      exact hIoc.compl.union (hS.compl.union (MeasurableSet.iInter fun k ↦
        (Lp.stronglyMeasurable (f k)).measurableSet_eq_fun stronglyMeasurable_const))
    have hset' : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | ∀ k, f k p = Γ p k} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦
        (Lp.stronglyMeasurable (f k)).measurableSet_eq_fun (hΓm k)
    filter_upwards [ItoFiltration.ae_ae_of_ae_predMeasure hset hzero,
      ItoFiltration.ae_ae_of_ae_predMeasure hset' hcoe, E.own_ident] with z hz hc hid hzH
    rw [ae_restrict_iff' measurableSet_Ioc] at hz hc
    filter_upwards [hz, hc, (hid.2 m).2] with s h1 h2 h3 hsI k
    have hs0 : 0 < s := lt_of_le_of_lt zero_le hsI.1
    have hsH : s ≤ E.horizon := hsI.2.trans h1H
    have hsτ : (s : WithTop ℝ≥0) ≤ τ z := (WithTop.coe_le_coe.mpr hsH).trans hzH
    have e : SN.coeff.amp (s, z) (SN.state s z) = E.ownLoading z s := h3 hs0 hsH hsτ
    rw [← e]
    change Γ (s, z) k = 0
    rw [← h2 ⟨hs0, hsH⟩ k]
    exact h1 ⟨hs0, hsH⟩ hsI hsτ k
  filter_upwards [E.ownPath_ae_level, ae_all_iff.mpr hlev] with z hlv hl
  obtain ⟨m, hm⟩ := hlv
  exact hl m hm

/-- **13.18 (P1), the actual half, on the mind's own noise.** For two unreflected coordinates and
t₀ ≤ t₁ within the horizon: almost surely the contrast of the run on the mind's own noise
(`StateExperiment.own`) stays constant through [t₀,t₁] exactly when, almost surely, its drift
contrast — the run's coefficients at its own state, input and focus — vanishes at almost every time
of (t₀,t₁) and the contrast of the mind's own loading of the two rows (`ownLoading`: the instance's
amplitude at the run's own state, input and focus), against every source, vanishes at almost every
time of (t₀,t₁]. -/
theorem own_contrast_const_iff (ci cj : CoordinateIndex (Fin N) n T Λ)
    (hci : mindFloor ci = false) (hcj : mindFloor cj = false) {t0 t1 : ℝ≥0} (h01 : t0 ≤ t1)
    (h1H : t1 ≤ E.horizon) :
    (∀ᵐ z ∂E.ground.μ, ∀ s ∈ Icc (t0 : ℝ) t1,
      (E.own.data.toPhysicalNoiseData.globalData z).state s ci -
          (E.own.data.toPhysicalNoiseData.globalData z).state s cj =
        (E.own.data.toPhysicalNoiseData.globalData z).state t0 ci -
          (E.own.data.toPhysicalNoiseData.globalData z).state t0 cj) ↔
    (∀ᵐ z ∂E.ground.μ,
      (∀ᵐ s, s ∈ Ioo (t0 : ℝ) t1 →
        assembledDrift (E.own.data.toPhysicalNoiseData.globalData z).data
            ((E.own.data.toPhysicalNoiseData.globalData z).input s)
            ((E.own.data.toPhysicalNoiseData.globalData z).pulse s)
            ((E.own.data.toPhysicalNoiseData.globalData z).state s) ci -
          assembledDrift (E.own.data.toPhysicalNoiseData.globalData z).data
            ((E.own.data.toPhysicalNoiseData.globalData z).input s)
            ((E.own.data.toPhysicalNoiseData.globalData z).pulse s)
            ((E.own.data.toPhysicalNoiseData.globalData z).state s) cj = 0) ∧
      ∀ᵐ s ∂timeMeasure, s ∈ Ioc t0 t1 → ∀ k,
        E.ownLoading z s ci k - E.ownLoading z s cj k = 0) := by
  have h01' : (t0 : ℝ) ≤ t1 := by exact_mod_cast h01
  constructor
  · intro hconst
    have hload := E.own_loading_zero ci cj hci hcj h01 h1H hconst
    filter_upwards [hconst, E.own_driver_const ci cj h01 h1H hload, hload] with z hz hd hl
    refine ⟨?_, hl⟩
    set G := E.own.data.toPhysicalNoiseData.globalData z
    have hint : ∀ c, IntervalIntegrable
        (fun r ↦ assembledDrift G.data (G.input r) (G.pulse r) (G.state r) c) volume t0 t1 :=
      fun c ↦ physicalGlobal_drift_coordinate_integrable G c t0.coe_nonneg h01'
    refine ae_zero_of_integral_zero_from h01' ((hint ci).sub (hint cj)) fun s hs ↦ ?_
    have hi := physicalGlobal_increment G ci hci t0.coe_nonneg hs.1
    have hj := physicalGlobal_increment G cj hcj t0.coe_nonneg hs.1
    have hs' : s.toNNReal ∈ Icc t0 t1 :=
      ⟨Real.le_toNNReal_iff_coe_le (t0.coe_nonneg.trans hs.1) |>.mpr hs.1,
        Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have hdd := hd s.toNNReal hs'
    rw [Real.toNNReal_coe] at hi hj
    rw [intervalIntegral.integral_sub
      (physicalGlobal_drift_coordinate_integrable G ci t0.coe_nonneg hs.1)
      (physicalGlobal_drift_coordinate_integrable G cj t0.coe_nonneg hs.1)]
    have := hz s hs
    linarith
  · intro hyp
    have hdrv := E.own_driver_const ci cj h01 h1H (by filter_upwards [hyp] with z hz using hz.2)
    filter_upwards [hyp, hdrv] with z hz hd s hs
    set G := E.own.data.toPhysicalNoiseData.globalData z
    have hi := physicalGlobal_increment G ci hci t0.coe_nonneg hs.1
    have hj := physicalGlobal_increment G cj hcj t0.coe_nonneg hs.1
    have hs' : s.toNNReal ∈ Icc t0 t1 :=
      ⟨Real.le_toNNReal_iff_coe_le (t0.coe_nonneg.trans hs.1) |>.mpr hs.1,
        Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have hdd := hd s.toNNReal hs'
    have h0 := integral_zero_of_ae_zero hs hz.1
    rw [intervalIntegral.integral_sub
      (physicalGlobal_drift_coordinate_integrable G ci t0.coe_nonneg hs.1)
      (physicalGlobal_drift_coordinate_integrable G cj t0.coe_nonneg hs.1)] at h0
    rw [Real.toNNReal_coe] at hi hj
    linarith

end StateExperiment

end
end MindFormal
