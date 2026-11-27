import MindFormal.Chapters.Ch07.OrderedHistory
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.28's rate spectra: the Laplace transforms that turn a population of observable decay or learning
rates into a retention or acquisition curve. The Gamma spectrum gives the shifted power, the Lévy
(positive stable of index 1/2) spectrum the root exponential, and their Gamma mixture the root
hyperbola. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Real
open scoped NNReal BigOperators Topology

/-! ### The Gaussian with a reciprocal term -/

/-- 12.28 (root-exponential row): the substitution u=w−b/w (Cauchy–Schlömilch):
∫_0^∞ e^{−(w−b/w)²}dw=√π/2 for b>0. -/
theorem integral_exp_neg_sq_sub_div {b : ℝ} (hb : 0 < b) :
    ∫ w in Ioi (0:ℝ), exp (-(w - b / w) ^ 2) = √π / 2 := by
  set f : ℝ → ℝ := fun w ↦ w - b / w
  set F : ℝ → ℝ := fun w ↦ exp (-(w - b / w) ^ 2)
  have hf' : ∀ w ∈ Ioi (0:ℝ), HasDerivWithinAt f (1 + b / w ^ 2) (Ioi 0) w := by
    intro w hw
    have hw0 : w ≠ 0 := (mem_Ioi.1 hw).ne'
    have := ((hasDerivAt_id' w).sub ((hasDerivAt_inv hw0).const_mul b))
    convert this.hasDerivWithinAt using 1
    · funext x; simp [f, div_eq_mul_inv]
    · field_simp; ring
  have hinj : InjOn f (Ioi 0) := by
    intro w1 hw1 w2 hw2 h
    have h1 : 0 < w1 := hw1
    have h2 : 0 < w2 := hw2
    simp only [f] at h
    field_simp at h
    nlinarith [mul_pos h1 h2, mul_pos (mul_pos h1 h2) hb]
  have himg : f '' Ioi 0 = univ := by
    ext u
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    have hs : 0 ≤ u ^ 2 + 4 * b := by positivity
    have hsq := Real.sq_sqrt hs
    have hspos : |u| < √(u ^ 2 + 4 * b) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    refine ⟨(u + √(u ^ 2 + 4 * b)) / 2, by linarith [neg_abs_le u], ?_⟩
    have hus : u + √(u ^ 2 + 4 * b) ≠ 0 := by linarith [neg_abs_le u]
    simp only [f]
    field_simp
    linear_combination hsq
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj
    (fun u ↦ exp (-u ^ 2))
  rw [himg, Measure.restrict_univ] at key
  have hgauss : ∫ u : ℝ, exp (-u ^ 2) = √π := by
    have := integral_gaussian 1
    simp only [neg_mul, one_mul, div_one] at this
    exact this
  rw [hgauss] at key
  -- the weighted integrand is integrable, since its integral is not zero
  set h : ℝ → ℝ := fun w ↦ |1 + b / w ^ 2| • exp (-f w ^ 2)
  have hh : ∀ w ∈ Ioi (0:ℝ), h w = F w + b / w ^ 2 * F w := by
    intro w hw
    simp only [h, F, f, smul_eq_mul]
    rw [abs_of_pos (by have : 0 < w := hw; positivity)]
    ring
  have hint : IntegrableOn h (Ioi 0) := by
    by_contra hni
    rw [integral_undef hni] at key
    exact (Real.sqrt_pos.2 Real.pi_pos).ne' key
  have hFm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable F).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (fun w ↦ b / w ^ 2 * F w) (volume.restrict (Ioi 0)) :=
    (by fun_prop : Measurable fun w : ℝ ↦ b / w ^ 2 * F w).aestronglyMeasurable
  have hFint : IntegrableOn F (Ioi 0) := by
    refine hint.mono' hFm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), hh w hw]
    have : 0 ≤ b / w ^ 2 * F w := by have : 0 < w := hw; positivity
    linarith
  have hGint : IntegrableOn (fun w ↦ b / w ^ 2 * F w) (Ioi 0) := by
    refine hint.mono' hGm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    have : 0 ≤ b / w ^ 2 * F w := by have : 0 < w := hw; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg this, hh w hw]
    have : 0 ≤ F w := (exp_pos _).le
    linarith
  -- the reciprocal substitution w ↦ b/w carries F to (b/w²)F
  have hrec : ∫ w in Ioi (0:ℝ), b / w ^ 2 * F w = ∫ w in Ioi (0:ℝ), F w := by
    have h1 := integral_comp_rpow_Ioi (fun y ↦ F (b * y) * b) (p := -1) (by norm_num)
    have h2 := integral_comp_mul_left_Ioi F 0 hb
    simp only [mul_zero, smul_eq_mul] at h2
    calc ∫ w in Ioi (0:ℝ), b / w ^ 2 * F w
        = ∫ x in Ioi (0:ℝ), (|(-1:ℝ)| * x ^ ((-1:ℝ) - 1)) • (F (b * x ^ (-1:ℝ)) * b) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
          have hx0 : 0 < x := hx
          simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
          rw [show (-1:ℝ) - 1 = -2 by norm_num, Real.rpow_neg hx0.le, Real.rpow_neg_one,
            show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
          have : F (b * x⁻¹) = F x := by
            simp only [F]; congr 1; field_simp; ring
          rw [this]; field_simp
      _ = ∫ y in Ioi (0:ℝ), F (b * y) * b := h1
      _ = ∫ w in Ioi (0:ℝ), F w := by
          rw [integral_mul_const, h2]; field_simp
  have hsplit : ∫ w in Ioi (0:ℝ), h w = (∫ w in Ioi (0:ℝ), F w) +
      ∫ w in Ioi (0:ℝ), b / w ^ 2 * F w := by
    rw [← integral_add hFint hGint]
    exact setIntegral_congr_fun measurableSet_Ioi hh
  have : ∫ w in Ioi (0:ℝ), h w = √π := key.symm
  rw [hsplit, hrec] at this
  linarith

/-- 12.28 (root-exponential row): J(b)=∫_0^∞e^{−w²−b²/w²}dw=(√π/2)e^{−2b} for b ≥ 0. -/
theorem integral_exp_neg_sq_sub_sq_div {b : ℝ} (hb : 0 ≤ b) :
    ∫ w in Ioi (0:ℝ), exp (-w ^ 2 - b ^ 2 / w ^ 2) = √π / 2 * exp (-2 * b) := by
  rcases eq_or_lt_of_le hb with rfl | hb
  · have := integral_gaussian_Ioi 1
    simp only [neg_mul, one_mul, div_one] at this
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      mul_zero, exp_zero, mul_one]
    exact this
  · rw [← integral_exp_neg_sq_sub_div hb, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hw0 : w ≠ 0 := (mem_Ioi.1 hw).ne'
    rw [← exp_add]
    congr 1
    field_simp
    ring

/-- 12.28 (shifted-power row): the Gamma density of shape k and rate a. -/
def gammaDensity (k a z : ℝ) : ℝ := a ^ k * z ^ (k - 1) * exp (-(a * z)) / Gamma k

/-- 12.28 (root-exponential row): the Lévy (positive stable, index ½) density with scale c,
c z^{−3/2}e^{−c²/(4z)}/(2√π). -/
def levyDensity (c z : ℝ) : ℝ := c / (2 * √π) * z ^ (-(3/2:ℝ)) * exp (-(c ^ 2 / (4 * z)))

/-- 12.28 (shifted-power row): a Gamma spectrum of observable rates, shape k and rate a, averages
e^{−zd} to (a/(a+d))^k=(1+d/a)^{−k}. -/
theorem gamma_laplace {k a d : ℝ} (hk : 0 < k) (ha : 0 < a) (hd : 0 ≤ d) :
    ∫ z in Ioi (0:ℝ), exp (-(z * d)) * gammaDensity k a z = (a / (a + d)) ^ k := by
  have hr : 0 < a + d := by linarith
  have h := integral_rpow_mul_exp_neg_mul_Ioi hk hr
  have hG : 0 < Gamma k := Gamma_pos_of_pos hk
  calc ∫ z in Ioi (0:ℝ), exp (-(z * d)) * gammaDensity k a z
      = ∫ z in Ioi (0:ℝ), a ^ k / Gamma k * (z ^ (k - 1) * exp (-((a + d) * z))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        simp only [gammaDensity]
        rw [show -((a + d) * z) = -(z * d) + -(a * z) by ring, exp_add]
        field_simp
    _ = a ^ k / Gamma k * ((1 / (a + d)) ^ k * Gamma k) := by rw [integral_const_mul, h]
    _ = (a / (a + d)) ^ k := by
        rw [div_rpow ha.le hr.le, div_rpow zero_le_one hr.le, one_rpow]
        field_simp

/-- 12.28 (root-exponential row): the Lévy integrand after z=v^{−2}:
2v^{−3}·e^{−v^{−2}d}·levy_c(v^{−2})=(c/√π)e^{−d/v²−c²v²/4}. -/
theorem levy_pointwise {c d v : ℝ} (hv : 0 < v) :
    |(-2:ℝ)| * v ^ ((-2:ℝ) - 1) * (exp (-(v ^ (-2:ℝ) * d)) * levyDensity c (v ^ (-2:ℝ))) =
      c / √π * exp (-(d / v ^ 2) - c ^ 2 * v ^ 2 / 4) := by
  have h2 : v ^ (-2:ℝ) = (v ^ 2)⁻¹ := by
    rw [Real.rpow_neg hv.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h3 : v ^ ((-2:ℝ) - 1) = (v ^ 3)⁻¹ := by
    rw [show (-2:ℝ) - 1 = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_natCast]
  have h32 : (v ^ (-2:ℝ)) ^ (-(3/2:ℝ)) = v ^ 3 := by
    rw [← Real.rpow_mul hv.le, show (-2:ℝ) * (-(3/2)) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  simp only [levyDensity]
  rw [h32, h3, h2, abs_neg, abs_two]
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hv3 : v ^ 3 ≠ 0 := by positivity
  have hAB : -((v ^ 2)⁻¹ * d) + -(c ^ 2 / (4 * (v ^ 2)⁻¹)) = -(d / v ^ 2) - c ^ 2 * v ^ 2 / 4 := by
    field_simp
    ring
  calc 2 * (v ^ 3)⁻¹ * (exp (-((v ^ 2)⁻¹ * d)) * (c / (2 * √π) * v ^ 3 *
        exp (-(c ^ 2 / (4 * (v ^ 2)⁻¹)))))
      = (2 * (v ^ 3)⁻¹ * (c / (2 * √π) * v ^ 3)) *
          (exp (-((v ^ 2)⁻¹ * d)) * exp (-(c ^ 2 / (4 * (v ^ 2)⁻¹)))) := by ring
    _ = c / √π * exp (-(d / v ^ 2) - c ^ 2 * v ^ 2 / 4) := by
        rw [← exp_add, hAB]
        congr 1
        field_simp

/-- 12.28 (root-exponential row): a Lévy spectrum of observable rates with scale c averages e^{−zd}
to e^{−c√d}. -/
theorem levy_laplace {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    ∫ z in Ioi (0:ℝ), exp (-(z * d)) * levyDensity c z = exp (-(c * √d)) := by
  set g : ℝ → ℝ := fun z ↦ exp (-(z * d)) * levyDensity c z
  set H : ℝ → ℝ := fun v ↦ c / √π * exp (-(d / v ^ 2) - c ^ 2 * v ^ 2 / 4)
  have h1 := integral_comp_rpow_Ioi g (p := -2) (by norm_num)
  have hc2 : 0 < 2 / c := by positivity
  have h2 := integral_comp_mul_left_Ioi H 0 hc2
  simp only [mul_zero, smul_eq_mul] at h1 h2
  have hJ := integral_exp_neg_sq_sub_sq_div (b := c * √d / 2) (by positivity)
  have hsq : (√d) ^ 2 = d := Real.sq_sqrt hd
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  calc ∫ z in Ioi (0:ℝ), exp (-(z * d)) * levyDensity c z
      = ∫ v in Ioi (0:ℝ), H v := by
        rw [← h1]
        exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ levy_pointwise hv
    _ = 2 / c * ∫ w in Ioi (0:ℝ), H (2 / c * w) := by
        rw [h2]; field_simp
    _ = 2 / c * ∫ w in Ioi (0:ℝ), c / √π * exp (-w ^ 2 - (c * √d / 2) ^ 2 / w ^ 2) := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
        have hw0 : w ≠ 0 := (mem_Ioi.1 hw).ne'
        simp only [H]
        congr 2
        field_simp
        rw [hsq]
        ring
    _ = exp (-(c * √d)) := by
        rw [integral_const_mul, hJ]
        field_simp

/-- 12.28: a nonnegative-valued integrand whose integral is nonzero is integrable. -/
theorem integrableOn_of_integral_ne_zero {f : ℝ → ℝ} {s : Set ℝ}
    (h : ∫ z in s, f z ≠ 0) : IntegrableOn f s := by
  by_contra hni
  exact h (integral_undef hni)

/-- 12.28 (shifted-power row): the cohort recall. Members with observable rate z read
π₀+π₁e^{−zd} (RC8.9's single-rate corner); under the Gamma spectrum the cohort recall is
π₀+π₁(a/(a+d))^k, the shifted power, and the density integrates to one. -/
theorem gamma_cohort {k a d π0 π1 : ℝ} (hk : 0 < k) (ha : 0 < a) (hd : 0 ≤ d) :
    ∫ z in Ioi (0:ℝ), gammaDensity k a z = 1 ∧
    ∫ z in Ioi (0:ℝ), (π0 + π1 * exp (-(z * d))) * gammaDensity k a z =
      π0 + π1 * (a / (a + d)) ^ k := by
  have h0 := gamma_laplace hk ha le_rfl (d := 0)
  simp only [mul_zero, neg_zero, exp_zero, one_mul, add_zero, div_self ha.ne', one_rpow] at h0
  have hd' := gamma_laplace hk ha hd
  have hpos : 0 < (a / (a + d)) ^ k := by positivity
  have i0 := integrableOn_of_integral_ne_zero (h0 ▸ one_ne_zero : ∫ z in Ioi (0:ℝ),
    gammaDensity k a z ≠ 0)
  have i1 := integrableOn_of_integral_ne_zero (hd' ▸ hpos.ne' : ∫ z in Ioi (0:ℝ),
    exp (-(z * d)) * gammaDensity k a z ≠ 0)
  refine ⟨h0, ?_⟩
  have : (fun z ↦ (π0 + π1 * exp (-(z * d))) * gammaDensity k a z) =
      fun z ↦ π0 * gammaDensity k a z + π1 * (exp (-(z * d)) * gammaDensity k a z) := by
    funext z; ring
  rw [this, integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul,
    integral_const_mul, h0, hd']
  ring

/-- 12.28 (root-exponential row): under the Lévy spectrum with scale c the cohort recall is
π₀+π₁e^{−c√d}, and the density integrates to one. -/
theorem levy_cohort {c d π0 π1 : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    ∫ z in Ioi (0:ℝ), levyDensity c z = 1 ∧
    ∫ z in Ioi (0:ℝ), (π0 + π1 * exp (-(z * d))) * levyDensity c z =
      π0 + π1 * exp (-(c * √d)) := by
  have h0 := levy_laplace hc le_rfl (d := 0)
  simp only [mul_zero, neg_zero, exp_zero, one_mul, Real.sqrt_zero] at h0
  have hd' := levy_laplace hc hd
  have i0 := integrableOn_of_integral_ne_zero (h0 ▸ one_ne_zero : ∫ z in Ioi (0:ℝ),
    levyDensity c z ≠ 0)
  have i1 := integrableOn_of_integral_ne_zero (hd' ▸ (exp_pos _).ne' : ∫ z in Ioi (0:ℝ),
    exp (-(z * d)) * levyDensity c z ≠ 0)
  refine ⟨h0, ?_⟩
  have : (fun z ↦ (π0 + π1 * exp (-(z * d))) * levyDensity c z) =
      fun z ↦ π0 * levyDensity c z + π1 * (exp (-(z * d)) * levyDensity c z) := by
    funext z; ring
  rw [this, integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul,
    integral_const_mul, h0, hd']
  ring

/-- 12.28 (root-hyperbolic row): a cohort whose Lévy scale c is itself Gamma distributed (shape k,
rate a) has recall π₀+π₁(a/(a+√d))^k=π₀+π₁(1+Γ_hyp√d)^{−k}, Γ_hyp=1/a; k=1 is the root hyperbola. -/
theorem roothyp_cohort {k a d π0 π1 : ℝ} (hk : 0 < k) (ha : 0 < a) (hd : 0 ≤ d) :
    ∫ c in Ioi (0:ℝ), gammaDensity k a c *
        ∫ z in Ioi (0:ℝ), (π0 + π1 * exp (-(z * d))) * levyDensity c z =
      π0 + π1 * (a / (a + √d)) ^ k := by
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun c ↦ (π0 + π1 * exp (-(c * √d))) *
    gammaDensity k a c) (fun c hc ↦ by
      rw [(levy_cohort (π0 := π0) (π1 := π1) (mem_Ioi.1 hc) hd).2]; ring)]
  exact (gamma_cohort hk ha (Real.sqrt_nonneg d)).2

/-- 12.28 (power acquisition deficit): with the learning rate z per exposure Gamma distributed, the
cohort recall after N exposures, π₀+π₁(1−e^{−zN}) per member (RC8.10), averages to
π₀+π₁[1−(a/(a+N))^k]. -/
theorem gamma_acquisition {k a π0 π1 : ℝ} (hk : 0 < k) (ha : 0 < a) (N : ℕ) :
    ∫ z in Ioi (0:ℝ), (π0 + π1 * (1 - exp (-(z * N)))) * gammaDensity k a z =
      π0 + π1 * (1 - (a / (a + N)) ^ k) := by
  have h := (gamma_cohort (π0 := π0 + π1) (π1 := -π1) hk ha (Nat.cast_nonneg N)).2
  rw [← show (π0 + π1) + -π1 * (a / (a + N)) ^ k = π0 + π1 * (1 - (a / (a + N)) ^ k) by ring, ← h]
  congr 1; funext z; ring

end
end MindFormal
