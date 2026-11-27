import MindFormal.Tools.StateNoise
import MindFormal.Tools.ItoExponential
set_option linter.style.header false

/-!
The exponential stray bound for an integrand bounded up to a stopping time, and noise that depends
on the state stopped where the state leaves a box, as a case of the noise interface whose failure is
the exponential one.

An integrand whose entries' squares sum to at most `σ²` almost everywhere has, on almost every
path, squared size at most `σ² H` over `(0, H]`; so by the exponential bound (`ItoExponential`)
its vector integral reaches `a` in absolute value by `H` with chance at most `2 exp(-a²/(2σ²H))`.
The integral stopped at a stopping time is the integral of the integrand cut there (`ItoStopping`),
so the same holds when the bound is only up to the stopping time.

The box: a half-width `wᵢ` for each coordinate. Its exit is the native event of the guards
`|Xᵢ| - wᵢ` read from the state of `StateNoise` (`NativeTimes`), a stopping time; at positive times
up to it the state is in the box. When the amplitude's row `i` has squared size at most `Gᵢ²` on
the box, the driver stopped at the exit meets `NoiseDriver` with failure
`Σᵢ 2 exp(-allow(a)ᵢ²/(2 Gᵢ² H))`, and up to the exit it is the state's own driver.
-/

namespace MindFormal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

omit mΩ in
/-- A loading bound along one path bounds its bracket. No bound outside
that path, or conditioning on a future enclosure, is involved. -/
theorem sqIntegral_le_of_path [Fintype J] (f : ℝ≥0 × Ω → J → ℝ) {H : ℝ≥0}
    {σ : ℝ} (ω : Ω)
    (hf : ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 H)), ∑ k, (f (s, ω) k) ^ 2 ≤ σ ^ 2) :
    sqIntegral H f ω ≤ ENNReal.ofReal (σ ^ 2 * H) := by
  unfold sqIntegral
  calc ∫⁻ s in Set.Ioc 0 H, ∑ k, ‖f (s, ω) k‖ₑ ^ 2 ∂timeMeasure
      ≤ ∫⁻ _ in Set.Ioc 0 H, ENNReal.ofReal (σ ^ 2) ∂timeMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [hf] with s hs
        have he : ∑ k, ‖f (s, ω) k‖ₑ ^ 2 = ENNReal.ofReal (∑ k, (f (s, ω) k) ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sq_nonneg _]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        rw [he]
        exact ENNReal.ofReal_le_ofReal hs
    _ = ENNReal.ofReal (σ ^ 2 * H) := by
        rw [setLIntegral_const, timeMeasure_Ioc_zero, ENNReal.ofReal_mul (sq_nonneg σ),
          ENNReal.ofReal_coe_nnreal]

/-- A bound holding almost everywhere for the integrand measure bounds the squared size over
`(0, H]` on almost every path. -/
theorem sqIntegral_le_of_ae [Fintype J] [IsProbabilityMeasure μ] {T : ℝ≥0}
    (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {σ : ℝ}
    (hf : ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f k z) ^ 2 ≤ σ ^ 2) {H : ℝ≥0} (hH : H ≤ T) :
    ∀ᵐ ω ∂μ, sqIntegral H (fun z k ↦ f k z) ω ≤ ENNReal.ofReal (σ ^ 2 * H) := by
  have hP : MeasurableSet[ℱ.predictable] {z | ∑ k, (f k z) ^ 2 ≤ σ ^ 2} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact measurableSet_le (Finset.measurable_sum _ fun k _ ↦
      (Lp.stronglyMeasurable (f k)).measurable.pow_const 2) measurable_const
  filter_upwards [ae_ae_of_ae_predMeasure hP hf] with ω hω
  exact sqIntegral_le_of_path (fun z k ↦ f k z) ω
    (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hH) hω)

/-- **The exponential stray bound for a bounded integrand**: when the squares of the integrand's
entries sum to at most `σ²` almost everywhere, `|Σₖ ∫₀ᵗ fₖ dBᵏ|` reaches `a > 0` by `H` with chance
at most `2 exp(-a²/(2σ²H))`. -/
theorem itoVecCont_exp_bounded [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) {σ : ℝ}
    (hσ : 0 < σ) (hf : ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (f k z) ^ 2 ≤ σ ^ 2) (H : ℝ≥0) {a : ℝ}
    (ha : 0 < a) :
    μ.real {ω | ∃ t ≤ H, a ≤ |itoVecCont B T f t ω|}
      ≤ 2 * Real.exp (-a ^ 2 / (2 * (σ ^ 2 * H))) := by
  set H' := min H T
  have hfrz : ∀ t ω, t ≤ H → itoVecCont B T f t ω = itoVecCont B T f (min t T) ω ∧
      min t T ≤ H' := fun t ω ht ↦
    ⟨(itoVecCont_min T f t ω).symm, min_le_min_right T ht⟩
  rcases eq_or_ne H' 0 with h0 | h0
  · have hempty : {ω | ∃ t ≤ H, a ≤ |itoVecCont B T f t ω|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_le]
      intro t ht
      obtain ⟨he, hle⟩ := hfrz t ω ht
      rw [h0, nonpos_iff_eq_zero] at hle
      rw [he, hle, (itoVecCont_spec hB T f).2.1 ω, abs_zero]
      exact ha
    rw [hempty, measureReal_empty]
    positivity
  have hH'pos : (0 : ℝ) < H' := by
    have := pos_iff_ne_zero.mpr h0
    exact_mod_cast this
  have hV : 0 < σ ^ 2 * H' := by positivity
  have hsub : {ω | ∃ t ≤ H, a ≤ |itoVecCont B T f t ω|} ≤ᵐ[μ]
      {ω | (∃ t ≤ H', a ≤ |itoVecCont B T f t ω|) ∧
        sqIntegral H' (fun z k ↦ f k z) ω ≤ ENNReal.ofReal (σ ^ 2 * H')} := by
    filter_upwards [sqIntegral_le_of_ae f hf (min_le_right H T)] with ω hω
    rintro ⟨t, ht, hat⟩
    obtain ⟨he, hle⟩ := hfrz t ω ht
    exact ⟨⟨min t T, hle, he ▸ hat⟩, hω⟩
  have hb := (measure_mono_ae hsub).trans
    (itoVecCont_exp_bound_abs hB f (min_le_right H T) ha hV)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hHH : (H' : ℝ) ≤ H := by exact_mod_cast (min_le_left H T)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by gcongr)

/-- **The exponential stray bound up to a stopping time**: when the squares of the integrand's
entries sum to at most `σ²` up to a stopping time `τ`, the integral stopped at `τ` reaches `a > 0`
in absolute value by `H` with chance at most `2 exp(-a²/(2σ²H))`. -/
theorem itoVecCont_exp_stopped [Fintype J] [IsProbabilityMeasure μ]
    (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} (f : J → Lp ℝ 2 (predMeasure ℱ μ T))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {σ : ℝ} (hσ : 0 < σ)
    (hf : ∀ᵐ z ∂(predMeasure ℱ μ T), z ∈ stopSet τ → ∑ k, (f k z) ^ 2 ≤ σ ^ 2) (H : ℝ≥0)
    {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ t ≤ H, a ≤ |stoppedProcess (itoVecCont B T f) τ t ω|}
      ≤ 2 * Real.exp (-a ^ 2 / (2 * (σ ^ 2 * H))) := by
  have hS := measurableSet_stopSet hτ
  set g : J → Lp ℝ 2 (predMeasure ℱ μ T) := fun k ↦ restrictPred (stopSet τ) hS (f k)
  have hg : ∀ᵐ z ∂(predMeasure ℱ μ T), ∑ k, (g k z) ^ 2 ≤ σ ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM _ hS (f k), hf] with z h1 h2
    by_cases hz : z ∈ stopSet τ
    · have he : ∀ k, g k z = f k z := fun k ↦ by
        change (indicatorCLM (stopSet τ) hS (f k) : _ → ℝ) z = _
        rw [h1 k, Set.indicator_of_mem hz]
      simp only [he]
      exact h2 hz
    · have he : ∀ k, g k z = 0 := fun k ↦ by
        change (indicatorCLM (stopSet τ) hS (f k) : _ → ℝ) z = _
        rw [h1 k, Set.indicator_of_notMem hz]
      simp only [he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
  have hsub : {ω | ∃ t ≤ H, a ≤ |stoppedProcess (itoVecCont B T f) τ t ω|} =ᵐ[μ]
      {ω | ∃ t ≤ H, a ≤ |itoVecCont B T g t ω|} := by
    filter_upwards [itoVecCont_stopSet hB T f hτ] with ω hω
    simp only [eq_iff_iff]
    exact exists_congr fun t ↦ by rw [hω t]
  rw [measureReal_congr hsub]
  exact itoVecCont_exp_bounded hB g hσ hg H ha

end ItoFiltration

/-! ### The box and its exit -/

namespace ItoFiltration

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Noise that depends on the state, stopped where the state leaves a box**: the data of
`StateNoise`, a half-width for each coordinate, and for each row of the amplitude a bound `Gᵢ > 0`
on its squared size over the box. -/
structure BoxNoise (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (I J : Type*) [Fintype I]
    [Fintype J] where
  base : StateNoise μ ℱ I J
  /-- The half-width of the box in each coordinate. -/
  box : I → ℝ
  /-- The bound on each row of the amplitude over the box. -/
  bound : I → ℝ
  bound_pos : ∀ i, 0 < bound i
  amp_le : ∀ z x, (∀ i, |x i| ≤ box i) → ∀ i, ∑ k, (base.coeff.amp z x i k) ^ 2 ≤ bound i ^ 2

namespace BoxNoise

variable {I : Type*} [Fintype I] [Fintype J] (N : BoxNoise μ ℱ I J)

/-- The guards of the box: `|Xᵢ| - wᵢ`, nonnegative where coordinate `i` reaches the box's edge. -/
def guard (t : ℝ≥0) (ω : Ω) (i : I) : ℝ := |N.base.state t ω i| - N.box i

/-- **The exit from the box**: the native event of the box's guards after time `0`. -/
def exit : Ω → WithTop ℝ≥0 := nativeTime N.guard fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)

theorem continuous_guard [IsProbabilityMeasure μ] (ω : Ω) (i : I) :
    Continuous fun t ↦ N.guard t ω i :=
  (((continuous_apply i).comp (N.base.state_spec.1.1 ω)).abs).sub continuous_const

/-- The exit from the box is a stopping time. -/
theorem isStoppingTime_exit [IsProbabilityMeasure μ] : IsStoppingTime ℱ N.exit := by
  obtain ⟨⟨-, ha, -, -⟩, -, -⟩ := N.base.state_spec
  refine isStoppingTime_nativeTime (fun i t ↦ ?_) (fun ω i ↦ N.continuous_guard ω i)
    (isStoppingTime_const ℱ 0)
  have hm : StronglyMeasurable[ℱ t] fun ω ↦ N.base.state t ω i :=
    (continuous_apply i).comp_stronglyMeasurable (ha t)
  let : MeasurableSpace Ω := ℱ t
  exact ((hm.measurable.abs).sub_const _).stronglyMeasurable

/-- **Up to the exit, at positive times, the state is in the box.** -/
theorem mem_box [IsProbabilityMeasure μ] {ω : Ω} {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : WithTop ℝ≥0) ≤ N.exit ω) (i : I) : |N.base.state s ω i| ≤ N.box i := by
  have hc : Continuous fun t ↦ N.guard t ω i := N.continuous_guard ω i
  have hlt : ∀ r < s, N.guard r ω i < 0 := by
    intro r hr
    by_contra hge
    push Not at hge
    have hle : N.exit ω ≤ r := (nativeTime_le_iff (fun j ↦ N.continuous_guard ω j) r).mpr
      ⟨r, le_rfl, WithTop.coe_le_coe.mpr zero_le, i, hge⟩
    exact absurd ((WithTop.coe_lt_coe.mpr hr).trans_le hs) (not_lt.mpr hle)
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  have h : N.guard s ω i ≤ 0 := by
    refine le_of_tendsto (hc.continuousWithinAt (s := Set.Iio s)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < s)
    exact (hlt r hr).le
  exact sub_nonpos.mp h

/-- The amplitude's row `i`, cut at the exit from the box. -/
def cutRow [IsProbabilityMeasure μ] (i : I) (k : J) : Lp ℝ 2 (predMeasure ℱ μ N.base.horizon) :=
  restrictPred (stopSet N.exit) (measurableSet_stopSet N.isStoppingTime_exit)
    (N.base.coeff.ampLp N.base.stateLp i k)

/-- Up to the exit, each row of the amplitude has squared size at most its bound. -/
theorem cutRow_le [IsProbabilityMeasure μ] (i : I) :
    ∀ᵐ z ∂(predMeasure ℱ μ N.base.horizon), ∑ k, (N.cutRow i k z) ^ 2 ≤ N.bound i ^ 2 := by
  obtain ⟨⟨hc, -, -, -⟩, -, -⟩ := N.base.state_spec
  have hS := measurableSet_stopSet N.isStoppingTime_exit
  filter_upwards [ae_all_iff.mpr fun k ↦ coeFn_indicatorCLM _ hS
      (N.base.coeff.ampLp N.base.stateLp i k),
    ae_all_iff.mpr fun k ↦ N.base.coeff.coeFn_ampLp N.base.stateLp i k,
    N.base.memLp_state.coeFn_toLp, ae_pos_predMeasure N.base.horizon] with z h1 h2 h3 h4
  by_cases hz : z ∈ stopSet N.exit
  · have he : ∀ k, N.cutRow i k z = N.base.coeff.amp z (N.base.state z.1 z.2) i k := fun k ↦ by
      change (indicatorCLM (stopSet N.exit) hS (N.base.coeff.ampLp N.base.stateLp i k) : _ → ℝ) z
        = _
      rw [h1 k, Set.indicator_of_mem hz, h2 k]
      change N.base.coeff.amp z (N.base.memLp_state.toLp _ z) i k = _
      rw [h3]
    simp only [he]
    exact N.amp_le z _ (fun j ↦ N.mem_box h4 hz j) i
  · have he : ∀ k, N.cutRow i k z = 0 := fun k ↦ by
      change (indicatorCLM (stopSet N.exit) hS (N.base.coeff.ampLp N.base.stateLp i k) : _ → ℝ) z
        = _
      rw [h1 k, Set.indicator_of_notMem hz]
    simp only [he, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity

open Classical in
/-- **The driver stopped at the exit from the box**: coordinate `i` is the continuous version of
`Σₖ ∫₀^{t ∧ T} 1{s ≤ exit} σᵢₖ(s, X_s) dBᵏ`; a row whose amplitude is identically zero drives
nothing. -/
def driverPath [IsProbabilityMeasure μ] (t : ℝ≥0) (ω : Ω) (i : I) : ℝ :=
  if ∀ z x k, N.base.coeff.amp z x i k = 0 then 0
  else itoVecCont N.base.sources N.base.horizon (N.cutRow i) t ω

/-- A row whose amplitude is identically zero drives nothing, on every path. -/
theorem driverPath_of_amp_zero [IsProbabilityMeasure μ] {i : I}
    (hi : ∀ z x k, N.base.coeff.amp z x i k = 0) (t : ℝ≥0) (ω : Ω) : N.driverPath t ω i = 0 := by
  simp only [driverPath, hi, implies_true, ↓reduceIte]

/-- **Up to the exit, the stopped driver is the state's own driver**, almost surely at all times. -/
theorem driverPath_eq_of_le_exit [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂μ, ∀ (t : ℝ≥0) (i : I), (t : WithTop ℝ≥0) ≤ N.exit ω →
      N.driverPath t ω i = N.base.driverPath t ω i := by
  have hτ := N.isStoppingTime_exit
  filter_upwards [N.base.driverPath_ae, ae_all_iff.mpr fun i ↦
    itoVecCont_stopSet N.base.brownian N.base.horizon (N.base.coeff.ampLp N.base.stateLp i) hτ]
    with ω h1 h2 t i ht
  by_cases hi : ∀ z x k, N.base.coeff.amp z x i k = 0
  · rw [N.driverPath_of_amp_zero hi, N.base.driverPath_of_amp_zero hi]
  · simp only [driverPath, hi, ↓reduceIte]
    rw [h1 t i]
    have e := h2 i t
    simp only [stoppedProcess] at e
    change itoVecCont N.base.sources N.base.horizon (N.cutRow i) t ω = _ at e
    rw [e]
    exact congrArg (fun r ↦ itoVecCont N.base.sources N.base.horizon
      (N.base.coeff.ampLp N.base.stateLp i) r ω) (stopTime_of_le ht)

/-- **The stopped driver meets the noise interface** with the exponential failure
`Σᵢ 2 exp(-allow(a)ᵢ²/(2 Gᵢ² H))`. -/
def driver : NoiseDriver μ ℱ I J where
  path t ω i := haveI := N.base.probability; N.driverPath t ω i
  continuous := by
    have := N.base.probability
    filter_upwards [ae_all_iff.mpr fun i ↦
      (itoVecCont_spec N.base.brownian N.base.horizon (N.cutRow i)).1] with ω h
    refine continuous_pi fun i ↦ ?_
    by_cases hi : ∀ z x k, N.base.coeff.amp z x i k = 0
    · simp only [driverPath, hi, implies_true, ↓reduceIte]
      exact continuous_const
    · simp only [driverPath, hi, ↓reduceIte]
      exact h i
  zero := Eventually.of_forall fun ω ↦ funext fun i ↦ by
    have := N.base.probability
    change N.driverPath 0 ω i = 0
    unfold driverPath
    split_ifs
    · rfl
    · exact (itoVecCont_spec N.base.brownian N.base.horizon (N.cutRow i)).2.1 ω
  adapted i t := by
    have := N.base.probability
    change StronglyMeasurable[ℱ t] fun ω ↦ N.driverPath t ω i
    unfold driverPath
    split_ifs
    · exact stronglyMeasurable_const
    · exact (itoVecCont_spec N.base.brownian N.base.horizon (N.cutRow i)).2.2.1 t
  allow := N.base.allow
  failure H a := ∑ i, 2 * Real.exp (-(N.base.allow a i) ^ 2 / (2 * (N.bound i ^ 2 * H)))
  stray H a ha := by
    have := N.base.probability
    have hsub : {ω | ¬ ∀ t, t ≤ H → ∀ i, |N.driverPath t ω i| ≤ N.base.allow a i}
        ⊆ ⋃ i, {ω | ∃ t ≤ H, N.base.allow a i ≤
            |itoVecCont N.base.sources N.base.horizon (N.cutRow i) t ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨t, ht, i, hi⟩ := hω
      refine Set.mem_iUnion.mpr ⟨i, t, ht, ?_⟩
      by_cases hz : ∀ z x k, N.base.coeff.amp z x i k = 0
      · rw [N.driverPath_of_amp_zero hz, abs_zero] at hi
        exact absurd hi (not_lt.mpr (N.base.allow_pos a ha i).le)
      · simp only [driverPath, hz, ↓reduceIte] at hi
        exact hi.le
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_))
    exact itoVecCont_exp_bounded N.base.brownian (N.cutRow i) (N.bound_pos i) (N.cutRow_le i) H
      (N.base.allow_pos a ha i)

end BoxNoise

/-- **The case of state-dependent noise stopped at a box's exit**: its data are `BoxNoise`, its
driver the state's noise stopped where the state leaves the box. -/
abbrev boxCase (Ω I J : Type*) [MeasurableSpace Ω] [Fintype I] [Fintype J] : NoiseCase Ω I J where
  Data μ ℱ := BoxNoise μ ℱ I J
  driver N := N.driver

end ItoFiltration

end
end MindFormal
