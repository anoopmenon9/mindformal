import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.28's logarithmic row: a positive mixture of exponential rates is analytic in the delay, so it
equals no nonconstant logarithm Γ₀-Γ₁log(d+c) on any open interval of positive delays; and the
log-uniform rate spectrum's evaluated curve (RC8.11) through the exponential integral E₁, its series
with Euler's constant, and the error of the logarithmic substitute. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Nat

/-! ### A positive mixture is not a logarithm -/

/-- 12.28 (paragraph 5): the Laplace transform ∫e^{-zs}dμ(z) of a measure μ on the rates, at a
complex argument s. -/
def mixtureTransform (μ : Measure ℝ) (s : ℂ) : ℂ := ∫ z, Complex.exp (-(z : ℂ) * s) ∂μ

/-- 12.28: the transform of a finite measure carried by the nonnegative rates is complex
differentiable on the right half plane. -/
theorem mixtureTransform_differentiableOn (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) : DifferentiableOn ℂ (mixtureTransform μ) {s | 0 < s.re} := by
  intro s0 hs0
  simp only [mem_ofPred_eq] at hs0
  set ε := s0.re / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hae : ∀ᵐ z ∂μ, 0 ≤ z := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext a; simp
    rw [this]; exact hμ
  have hcont (s : ℂ) : Continuous fun z : ℝ ↦ Complex.exp (-(z : ℂ) * s) := by fun_prop
  have hint : Integrable (fun z : ℝ ↦ Complex.exp (-(z : ℂ) * s0)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hcont s0).aestronglyMeasurable ?_
    filter_upwards [hae] with z hz
    rw [Complex.norm_exp]
    have : (-(z : ℂ) * s0).re = -z * s0.re := by simp
    rw [this, Real.exp_le_one_iff]
    nlinarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s (z : ℝ) ↦ Complex.exp (-(z : ℂ) * s))
    (F' := fun s (z : ℝ) ↦ -(z : ℂ) * Complex.exp (-(z : ℂ) * s)) (x₀ := s0)
    (bound := fun _ ↦ 1 / ε) (Metric.ball_mem_nhds s0 hεpos)
    (Eventually.of_forall fun s ↦ (hcont s).aestronglyMeasurable) hint
    ((Complex.continuous_ofReal.neg.mul (hcont s0)).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · filter_upwards [hae] with z hz s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre : ε < s.re := by
      have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have := abs_lt.mp (lt_of_le_of_lt h1 hs)
      rw [hε]; linarith [this.1]
    rw [norm_mul, Complex.norm_exp, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz]
    have : (-(z : ℂ) * s).re = -z * s.re := by simp
    rw [this]
    have h2 : z * Real.exp (-z * s.re) ≤ z * Real.exp (-z * ε) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hz
    have h3 : z * Real.exp (-z * ε) ≤ 1 / ε := by
      rw [le_div_iff₀ hεpos]
      have he := Real.add_one_le_exp (z * ε)
      have hinv : Real.exp (-z * ε) * Real.exp (z * ε) = 1 := by
        rw [← Real.exp_add]; ring_nf; simp
      have hp := Real.exp_pos (-z * ε)
      nlinarith
    linarith
  · filter_upwards with z s _
    have h := ((hasDerivAt_id s).const_mul (-(z : ℂ))).cexp
    simpa [mul_comm] using h

/-- 12.28 (the logarithmic row): no finite measure μ carried by the nonnegative rates has
∫e^{-zd}dμ(z)=Γ₀-Γ₁log(d+c) on an open interval (a,b) of positive delays, for any Γ₁ ≠ 0 and any
origin shift c ≥ 0: both sides are analytic on the right half plane, so the equality would extend to
every positive delay, where the mixture stays in [0,μ(ℝ)] and the logarithm leaves it. -/
theorem mixture_ne_log (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Iio 0) = 0)
    {Γ0 Γ1 c a b : ℝ} (hΓ1 : Γ1 ≠ 0) (hc : 0 ≤ c) (ha : 0 < a) (hab : a < b) :
    ¬ ∀ d ∈ Ioo a b, ∫ z, Real.exp (-z * d) ∂μ = Γ0 - Γ1 * Real.log (d + c) := by
  intro h
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hF : AnalyticOnNhd ℂ (mixtureTransform μ) U :=
    (mixtureTransform_differentiableOn μ hμ).analyticOnNhd hUo
  set G : ℂ → ℂ := fun s ↦ (Γ0 : ℂ) - Γ1 * Complex.log (s + c) with hG
  have hGa : AnalyticOnNhd ℂ G U := by
    intro s hs
    have hm : s + c ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left
      simp only [mem_ofPred_eq, hU] at hs
      simp; linarith
    have h1 : AnalyticAt ℂ (fun s : ℂ ↦ s + (c : ℂ)) s := analyticAt_id.add analyticAt_const
    exact analyticAt_const.sub (analyticAt_const.mul (h1.clog hm))
  have hreal (d : ℝ) (hd : 0 < d) : mixtureTransform μ (d : ℂ) =
      ((∫ z, Real.exp (-z * d) ∂μ : ℝ) : ℂ) := by
    unfold mixtureTransform
    rw [← integral_complex_ofReal]
    congr 1
    funext z
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  have hGreal (d : ℝ) (hd : 0 ≤ d) : G (d : ℂ) = ((Γ0 - Γ1 * Real.log (d + c) : ℝ) : ℂ) := by
    simp only [hG]
    push_cast
    rw [← Complex.ofReal_add, ← Complex.ofReal_log (by linarith)]
  set x0 := (a + b) / 2 with hx0
  have hx0m : x0 ∈ Ioo a b := ⟨by rw [hx0]; linarith, by rw [hx0]; linarith⟩
  have hx0U : (x0 : ℂ) ∈ U := by simp [hU]; linarith [hx0m.1]
  have hfreq : ∃ᶠ s in 𝓝[≠] (x0 : ℂ), mixtureTransform μ s = G s := by
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] x0, mixtureTransform μ (x : ℂ) = G (x : ℂ) := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx0m.1 hx0m.2)] with x hx
      rw [hreal x (ha.trans hx.1), hGreal x (ha.trans hx.1).le, h x hx]
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] x0) (𝓝[≠] (x0 : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    exact ht.frequently hev.frequently
  have heq := hF.eqOn_of_preconnected_of_frequently_eq hGa hUc hx0U hfreq
  -- a delay where the logarithm leaves [0, μ(ℝ)]
  set M := μ.real univ with hM
  have hM0 : 0 ≤ M := measureReal_nonneg
  set K := (|Γ0| + M + 1) / |Γ1| with hK
  have hΓ1a : 0 < |Γ1| := abs_pos.mpr hΓ1
  set d := Real.exp K with hd
  have hdpos : 0 < d := Real.exp_pos K
  have hlog : K ≤ Real.log (d + c) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hV := heq (show (d : ℂ) ∈ U by simpa [hU] using hdpos)
  rw [hreal d hdpos, hGreal d hdpos.le] at hV
  have hVr : ∫ z, Real.exp (-z * d) ∂μ = Γ0 - Γ1 * Real.log (d + c) := Complex.ofReal_injective hV
  have hae : ∀ᵐ z ∂μ, 0 ≤ z := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext a; simp
    rw [this]; exact hμ
  have hV0 : 0 ≤ ∫ z, Real.exp (-z * d) ∂μ := integral_nonneg fun z ↦ (Real.exp_pos _).le
  have hVM : ∫ z, Real.exp (-z * d) ∂μ ≤ M := by
    have hb : ∫ z, Real.exp (-z * d) ∂μ ≤ ∫ _z, (1 : ℝ) ∂μ := by
      apply integral_mono_ae _ (integrable_const 1)
      · filter_upwards [hae] with z hz
        rw [Real.exp_le_one_iff]; nlinarith
      · refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
        filter_upwards [hae] with z hz
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
    simpa [hM] using hb
  have hKmul : |Γ1| * K = |Γ0| + M + 1 := by rw [hK]; field_simp
  rcases lt_or_gt_of_ne hΓ1 with hneg | hpos
  · have habs : |Γ1| = -Γ1 := abs_of_neg hneg
    have : Γ0 - Γ1 * Real.log (d + c) ≥ Γ0 + |Γ1| * K := by
      rw [habs]; nlinarith
    have hΓ0 := neg_abs_le Γ0
    linarith
  · have habs : |Γ1| = Γ1 := abs_of_pos hpos
    have : Γ0 - Γ1 * Real.log (d + c) ≤ Γ0 - |Γ1| * K := by
      rw [habs]; nlinarith
    have hΓ0 := le_abs_self Γ0
    linarith

/-! ### The exponential integral and the log-uniform spectrum -/

/-- 12.28 (RC8.11): the exponential integral E₁(z)=∫_z^∞e^{-w}/w dw. -/
def expIntegralE1 (z : ℝ) : ℝ := ∫ w in Ioi z, Real.exp (-w) / w

/-- 12.28 (RC8.11): the entire function Ein(z)=∫_0^z(1-e^{-w})/w dw. -/
def expIntegralEin (z : ℝ) : ℝ := ∫ w in (0:ℝ)..z, (1 - Real.exp (-w)) / w

/-- 12.28 (RC8.11): the log-uniform spectrum's curve, the Laplace transform of the rate density 1/(z
log(Ω_hi/Ω_lo)) on [Ω_lo,Ω_hi]. -/
def logUniformCurve (lo hi d : ℝ) : ℝ :=
  (∫ z in lo..hi, Real.exp (-z * d) / z) / Real.log (hi / lo)

theorem integrableOn_exp_div {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun w ↦ Real.exp (-w) / w) (Ioi z) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi z one_pos).div_const z) ?_ ?_
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun w hw ↦ (hz.trans hw).ne') |>.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have hw0 : 0 < w := hz.trans hw
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hw0)]
    simp only [neg_mul, one_mul]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hz hw.le

/-- 12.28 (RC8.11): 0 ≤ E₁(z) ≤ e^{-z}/z for z > 0. -/
theorem expIntegralE1_bounds {z : ℝ} (hz : 0 < z) :
    0 ≤ expIntegralE1 z ∧ expIntegralE1 z ≤ Real.exp (-z) / z := by
  constructor
  · apply setIntegral_nonneg measurableSet_Ioi
    intro w hw
    exact div_nonneg (Real.exp_pos _).le (hz.trans hw).le
  · unfold expIntegralE1
    have h2 : IntegrableOn (fun w ↦ Real.exp (-w) / z) (Ioi z) := by
      have h := exp_neg_integrableOn_Ioi z one_pos
      simp only [neg_mul, one_mul] at h
      exact h.div_const z
    calc ∫ w in Ioi z, Real.exp (-w) / w ≤ ∫ w in Ioi z, Real.exp (-w) / z := by
          apply setIntegral_mono_on (integrableOn_exp_div hz) h2 measurableSet_Ioi
          intro w hw
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le hz hw.le
      _ = Real.exp (-z) / z := by rw [integral_div, integral_exp_neg_Ioi]

/-- 12.28 (RC8.11): for a, b > 0, ∫_a^b e^{-w}/w dw = E₁(a)-E₁(b). -/
theorem integral_exp_div_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ w in a..b, Real.exp (-w) / w = expIntegralE1 a - expIntegralE1 b := by
  have key {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
      ∫ w in p..q, Real.exp (-w) / w = expIntegralE1 p - expIntegralE1 q := by
    rw [intervalIntegral.integral_of_le hpq]
    unfold expIntegralE1
    rw [← Ioc_union_Ioi_eq_Ioi hpq, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_exp_div hp).mono_set Ioc_subset_Ioi_self)
      ((integrableOn_exp_div hp).mono_set (Ioi_subset_Ioi hpq))]
    ring
  rcases le_total a b with hab | hba
  · exact key ha hab
  · rw [intervalIntegral.integral_symm, key hb hba]; ring

/-- 12.28 (RC8.11): on (0,z] the integrand (1-e^{-w})/w lies in [0,1], so 0 ≤ Ein(z) ≤ z for z ≥ 0.
-/
theorem expIntegralEin_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ expIntegralEin z ∧ expIntegralEin z ≤ z := by
  have hint01 (w : ℝ) (hw : 0 ≤ w) :
      0 ≤ (1 - Real.exp (-w)) / w ∧ (1 - Real.exp (-w)) / w ≤ 1 := by
    rcases eq_or_lt_of_le hw with h | hw
    · subst h; simp
    have h1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    exact ⟨div_nonneg (by linarith) hw.le, by rw [div_le_one hw]; linarith⟩
  have hmeas : IntervalIntegrable (fun w ↦ (1 - Real.exp (-w)) / w) volume 0 z := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const ?_ ?_
    · exact ((measurable_const.sub (Real.measurable_exp.comp measurable_neg)).div
        measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with w hw
      rw [uIoc_of_le hz] at hw
      rw [Real.norm_eq_abs, abs_of_nonneg (hint01 w hw.1.le).1]
      exact (hint01 w hw.1.le).2
  constructor
  · exact intervalIntegral.integral_nonneg hz fun w hw ↦ (hint01 w hw.1).1
  · calc expIntegralEin z ≤ ∫ w in (0:ℝ)..z, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hz hmeas intervalIntegrable_const
            fun w hw ↦ (hint01 w hw.1).2
      _ = z := by simp

/-- 12.28 (RC8.11): (1-e^{-w})/w is interval integrable on any interval of nonnegative times. -/
theorem ein_integrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun w ↦ (1 - Real.exp (-w)) / w) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const ?_ ?_
  · exact ((measurable_const.sub (Real.measurable_exp.comp measurable_neg)).div
      measurable_id).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with w hw
    have hw0 : 0 ≤ w := by
      rcases le_total a b with h | h
      · rw [uIoc_of_le h] at hw; linarith [hw.1]
      · rw [uIoc_of_ge h] at hw; linarith [hw.1]
    rcases eq_or_lt_of_le hw0 with h | hw0
    · subst h; simp
    have h1 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hw0.le), div_le_one hw0]
    linarith

/-- 12.28 (RC8.11): E₁(z)+log z-Ein(z) is the same number at every z > 0. -/
theorem e1_log_ein_const {z : ℝ} (hz : 0 < z) :
    expIntegralE1 z + Real.log z - expIntegralEin z = expIntegralE1 1 - expIntegralEin 1 := by
  have h1 := integral_exp_div_eq hz one_pos
  have h2 : ∫ w in z..1, w⁻¹ = -Real.log z := by
    rw [integral_inv_of_pos hz one_pos, one_div, Real.log_inv]
  have h3 : expIntegralEin 1 - expIntegralEin z = ∫ w in z..1, (1 - Real.exp (-w)) / w := by
    unfold expIntegralEin
    rw [← intervalIntegral.integral_add_adjacent_intervals (ein_integrable le_rfl hz.le)
      (ein_integrable hz.le zero_le_one)]
    ring
  have hc : ContinuousOn (fun w ↦ Real.exp (-w) / w) (uIcc z 1) := by
    refine (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id ?_
    intro w hw
    have : 0 < min z 1 := lt_min hz one_pos
    exact (this.trans_le hw.1).ne'
  have h4 : (∫ w in z..1, Real.exp (-w) / w) + ∫ w in z..1, (1 - Real.exp (-w)) / w =
      ∫ w in z..1, w⁻¹ := by
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable)
      (ein_integrable hz.le zero_le_one)]
    apply intervalIntegral.integral_congr
    intro w hw
    have : 0 < min z 1 := lt_min hz one_pos
    have hw0 : w ≠ 0 := (this.trans_le hw.1).ne'
    simp only
    field_simp
    ring
  linarith

/-- 12.28 (RC8.11): log t·e^{-t} is integrable on (z,∞) for z > 0. -/
theorem integrableOn_log_exp {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t ↦ Real.log t * Real.exp (-t)) (Ioi z) := by
  have hG := Real.GammaIntegral_convergent (show (0:ℝ) < 2 by norm_num)
  have hG' : IntegrableOn (fun t ↦ t * Real.exp (-t)) (Ioi z) := by
    refine (hG.mono_set (Ioi_subset_Ioi hz.le)).congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp only
    rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  have hE : IntegrableOn (fun t ↦ |Real.log z| * Real.exp (-t)) (Ioi z) := by
    have h := exp_neg_integrableOn_Ioi z one_pos
    simp only [neg_mul, one_mul] at h
    exact h.const_mul _
  refine Integrable.mono' (hE.add hG') ?_ ?_
  · exact ((Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hz.trans ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hl : |Real.log t| ≤ |Real.log z| + t := by
      rw [abs_le]
      constructor
      · have := Real.log_le_log hz ht.le
        have := neg_abs_le (Real.log z)
        linarith
      · have := Real.log_le_sub_one_of_pos ht0
        have := abs_nonneg (Real.log z)
        linarith
    have he := Real.exp_pos (-t)
    simp only [Pi.add_apply]
    nlinarith

/-- 12.28 (RC8.11): for z > 0, ∫_z^∞ log t·e^{-t}dt = e^{-z}log z+E₁(z), by parts. -/
theorem integral_log_exp_Ioi {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi z, Real.log t * Real.exp (-t) = Real.exp (-z) * Real.log z + expIntegralE1 z := by
  have hu : ∀ x ∈ Ioi z, HasDerivAt Real.log x⁻¹ x := fun x hx ↦
    Real.hasDerivAt_log (hz.trans hx).ne'
  have hv : ∀ x ∈ Ioi z, HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have h1 := ((hasDerivAt_neg x).exp).neg
    convert h1 using 1
    ring
  have huv' : IntegrableOn (Real.log * fun t ↦ Real.exp (-t)) (Ioi z) := integrableOn_log_exp hz
  have hu'v : IntegrableOn ((fun x : ℝ ↦ x⁻¹) * fun t ↦ -Real.exp (-t)) (Ioi z) := by
    refine ((integrableOn_exp_div hz).neg).congr_fun ?_ measurableSet_Ioi
    intro t _
    simp only [Pi.mul_apply, Pi.neg_apply]
    ring
  have hzero : Tendsto (Real.log * fun t ↦ -Real.exp (-t)) (𝓝[>] z)
      (𝓝 (Real.log z * -Real.exp (-z))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((Real.continuousAt_log hz.ne').mul
      (Real.continuous_exp.comp continuous_neg).neg.continuousAt).tendsto
  have hinf : Tendsto (Real.log * fun t ↦ -Real.exp (-t)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at h1
    apply squeeze_zero_norm' _ h1
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp only [Pi.mul_apply, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
    rw [abs_of_nonneg h0]
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < t)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
  rw [h]
  unfold expIntegralE1
  have he : ∫ x in Ioi z, x⁻¹ * -Real.exp (-x) = -∫ w in Ioi z, Real.exp (-w) / w := by
    rw [← integral_neg]
    congr 1
    funext x
    ring
  rw [he]
  ring

/-- 12.28 (RC8.11): E₁(z)+log z+γ = Ein(z) for every z > 0, γ Euler's constant. -/
theorem e1_add_log (z : ℝ) (hz : 0 < z) :
    expIntegralE1 z + Real.log z + Real.eulerMascheroniConstant = expIntegralEin z := by
  set c := expIntegralE1 1 - expIntegralEin 1 with hc
  set f : ℝ → ℝ := fun t ↦ Real.log t * Real.exp (-t) with hf
  have hfint : ∀ a b, IntervalIntegrable f volume a b := fun a b ↦
    intervalIntegral.intervalIntegrable_log'.mul_continuousOn
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hI0 : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hfint 0 1)).union
      (integrableOn_log_exp one_pos)
  -- the constant through the limit at 0+
  have hφ (x : ℝ) (hx : 0 < x) : c = (∫ t in Ioi 0, f t) - (∫ t in (0:ℝ)..x, f t) +
      (1 - Real.exp (-x)) * Real.log x - expIntegralEin x := by
    have h1 := e1_log_ein_const hx
    have h2 := integral_log_exp_Ioi hx
    have h3 : (∫ t in Ioi 0, f t) = (∫ t in (0:ℝ)..x, f t) + ∫ t in Ioi x, f t := by
      rw [intervalIntegral.integral_of_le hx.le, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (hI0.mono_set Ioc_subset_Ioi_self) (hI0.mono_set (Ioi_subset_Ioi hx.le)),
        Ioc_union_Ioi_eq_Ioi hx.le]
    simp only [hf] at h3 ⊢
    rw [hc]
    linarith
  have hlim : Tendsto (fun x ↦ (∫ t in Ioi 0, f t) - (∫ t in (0:ℝ)..x, f t) +
      (1 - Real.exp (-x)) * Real.log x - expIntegralEin x) (𝓝[>] 0)
      (𝓝 ((∫ t in Ioi 0, f t) - 0 + 0 - 0)) := by
    have hA : Tendsto (fun x ↦ ∫ t in (0:ℝ)..x, f t) (𝓝[>] 0) (𝓝 0) := by
      have := (intervalIntegral.continuous_primitive hfint 0).continuousAt (x := 0)
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    have hB : Tendsto (fun x ↦ (1 - Real.exp (-x)) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have hxl : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
        have := Real.continuous_mul_log.continuousAt (x := 0)
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      apply squeeze_zero_norm' _ (by simpa using hxl.norm)
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      have h1 : 0 ≤ 1 - Real.exp (-x) := by
        have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have h2 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
      simp only [abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have hC : Tendsto expIntegralEin (𝓝[>] 0) (𝓝 0) := by
      apply squeeze_zero' _ _ (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (expIntegralEin_bounds (le_of_lt hx)).1
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact (expIntegralEin_bounds (le_of_lt hx)).2
    exact ((tendsto_const_nhds.sub hA).add hB).sub hC
  have hconst : Tendsto (fun _ : ℝ ↦ c) (𝓝[>] 0) (𝓝 ((∫ t in Ioi 0, f t) - 0 + 0 - 0)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hφ x hx).symm
  have hcv : c = ∫ t in Ioi 0, f t := by
    have := tendsto_nhds_unique tendsto_const_nhds hconst
    linarith
  have hγ : Real.eulerMascheroniConstant = -∫ t in Ioi 0, f t := by
    rw [Real.eulerMascheroniConstant_eq_neg_integral_log]
  have h1 := e1_log_ein_const hz
  linarith

/-- 12.28 (RC8.11): for z > 0, Ein(z)=Σ_{m≥0}(-1)^m z^{m+1}/((m+1)(m+1)!), termwise from
(1-e^{-w})/w=Σ_m(-1)^m w^m/(m+1)!. -/
theorem expIntegralEin_hasSum {z : ℝ} (hz : 0 < z) :
    HasSum (fun m : ℕ ↦ (-1) ^ m * z ^ (m + 1) / ((m + 1) * (m + 1)!)) (expIntegralEin z) := by
  have hser (t : ℝ) (ht : t ≠ 0) :
      HasSum (fun m : ℕ ↦ (-1) ^ m * t ^ m / (m + 1)!) ((1 - Real.exp (-t)) / t) := by
    have he := NormedSpace.expSeries_div_hasSum_exp (-t)
    rw [← Real.exp_eq_exp_ℝ] at he
    have hs := (hasSum_nat_add_iff' 1).mpr he
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one] at hs
    have hs2 := (hs.neg).div_const t
    convert hs2 using 1
    · funext m
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · ring
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := z) (f := fun w ↦ (1 - Real.exp (-w)) / w)
    (F := fun (m : ℕ) (w : ℝ) ↦ (-1) ^ m * w ^ m / (m + 1)!)
    (fun m _ ↦ z ^ m / m !)
    (fun m ↦ (by fun_prop : Continuous fun w : ℝ ↦
      (-1) ^ m * w ^ m / (m + 1)!).aestronglyMeasurable)
    ?_ ?_ ?_ ?_
  · convert key using 1
    · funext m
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
      field_simp
      ring
    · rfl
  · intro m
    filter_upwards with w hw
    rw [uIoc_of_le hz.le] at hw
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0:ℝ) < (m + 1)!), abs_pow, abs_of_pos (hw.1)]
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hw.1.le hw.2 m) (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  · filter_upwards with w _
    exact Real.summable_pow_div_factorial z
  · exact intervalIntegrable_const
  · filter_upwards with w hw
    rw [uIoc_of_le hz.le] at hw
    exact hser w hw.1.ne'

/-- 12.28 (RC8.11): E₁'s series, E₁(z)=-γ-log z-Σ_{m≥1}(-z)^m/(m·m!) for z > 0, absolutely
convergent. -/
theorem expIntegralE1_series {z : ℝ} (hz : 0 < z) :
    HasSum (fun m : ℕ ↦ (-z) ^ (m + 1) / ((m + 1) * (m + 1)!))
      (-Real.eulerMascheroniConstant - Real.log z - expIntegralE1 z) := by
  have h := (expIntegralEin_hasSum hz).neg
  have he := e1_add_log z hz
  convert h using 1
  · funext m
    rw [neg_pow, pow_succ (-1 : ℝ) m]
    ring
  · linarith

/-- 12.28 (RC8.11): the log-uniform curve starts at one and, for d > 0, is (E₁(Ω_lo d)-E₁(Ω_hi
d))/log(Ω_hi/Ω_lo). -/
theorem logUniformCurve_eq {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) :
    logUniformCurve lo hi 0 = 1 ∧ ∀ d, 0 < d →
      logUniformCurve lo hi d = (expIntegralE1 (lo * d) - expIntegralE1 (hi * d)) /
        Real.log (hi / lo) := by
  have hhi : 0 < hi := hlo.trans hlh
  have hL : 0 < Real.log (hi / lo) := Real.log_pos ((one_lt_div hlo).mpr hlh)
  constructor
  · unfold logUniformCurve
    simp only [mul_zero, Real.exp_zero, one_div]
    rw [integral_inv_of_pos hlo hhi, div_self hL.ne']
  · intro d hd
    unfold logUniformCurve
    congr 1
    have hc := intervalIntegral.integral_comp_mul_right (fun w ↦ Real.exp (-w) / w) hd.ne'
      (a := lo) (b := hi)
    have hl : (∫ z in lo..hi, Real.exp (-z * d) / z) =
        d * ∫ z in lo..hi, (fun w ↦ Real.exp (-w) / w) (z * d) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro z hz
      have hz0 : 0 < z := by
        rw [uIcc_of_le hlh.le] at hz; exact hlo.trans_le hz.1
      simp only
      rw [neg_mul]
      field_simp
    rw [hl, hc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul,
      integral_exp_div_eq (mul_pos hlo hd) (mul_pos hhi hd)]

/-- 12.28 (RC8.11): the log-uniform curve is within (Ω_lo d+e^{-Ω_hi d}/(Ω_hi d))/log(Ω_hi/Ω_lo) of
the logarithm (-γ-log(Ω_lo d))/log(Ω_hi/Ω_lo), for d > 0. -/
theorem logUniformCurve_error {lo hi d : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hd : 0 < d) :
    |logUniformCurve lo hi d -
        (-Real.eulerMascheroniConstant - Real.log (lo * d)) / Real.log (hi / lo)| ≤
      (lo * d + Real.exp (-(hi * d)) / (hi * d)) / Real.log (hi / lo) := by
  have hhi : 0 < hi := hlo.trans hlh
  have hL : 0 < Real.log (hi / lo) := Real.log_pos ((one_lt_div hlo).mpr hlh)
  have ha : 0 < lo * d := mul_pos hlo hd
  have hb : 0 < hi * d := mul_pos hhi hd
  rw [(logUniformCurve_eq hlo hlh).2 d hd, ← sub_div, abs_div, abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  have he := e1_add_log (lo * d) ha
  have hein := expIntegralEin_bounds ha.le
  have he1 := expIntegralE1_bounds hb
  have : expIntegralE1 (lo * d) - expIntegralE1 (hi * d) -
      (-Real.eulerMascheroniConstant - Real.log (lo * d)) =
      expIntegralEin (lo * d) - expIntegralE1 (hi * d) := by linarith
  rw [this, abs_le]
  constructor <;> linarith [hein.1, hein.2, he1.1, he1.2]

end
end MindFormal
