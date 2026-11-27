import Mathlib
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
13.13's comparison curves as functions: the acquisition factor, the overshadowing ratio, the
limiting bank's derivative, the delay integral with its error-function form and its delay
derivative, and the scalar-closure test of a linear read. They name no object of the equations;
chapter 8's statements apply them to the held comparisons of `Ch08/ValueWriter`. Nothing here is
tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Real
open scoped BigOperators Topology

/-! ### Acquisition and overshadowing -/

/-- 13.13 (9)–(10): ∫_0^te^{−γ(t−w)}dw=(1−e^{−γt})/γ. -/
theorem integral_exp_decay {γ t : ℝ} (hγ : γ ≠ 0) :
    ∫ w in (0:ℝ)..t, exp (-γ * (t - w)) = (1 - exp (-γ * t)) / γ := by
  have hder : ∀ x ∈ uIcc 0 t,
      HasDerivAt (fun w ↦ exp (-γ * (t - w)) / γ) (exp (-γ * (t - x))) x := by
    intro x _
    have h0 : HasDerivAt (fun w : ℝ ↦ -γ * (t - w)) γ x := by
      simpa using ((hasDerivAt_id x).const_sub t).const_mul (-γ)
    convert (h0.exp).div_const γ using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((by fun_prop : Continuous
    (fun w ↦ exp (-γ * (t - w)))).intervalIntegrable 0 t)]
  simp only [sub_self, mul_zero, exp_zero, sub_zero]
  field_simp

/-- 13.14 (H8): ∫_0^te^{−κs}ds=(1−e^{−κt})/κ. -/
theorem integral_exp_neg {κ t : ℝ} (hκ : κ ≠ 0) :
    ∫ s in (0:ℝ)..t, exp (-κ * s) = (1 - exp (-κ * t)) / κ := by
  have hder : ∀ x ∈ uIcc 0 t, HasDerivAt (fun s ↦ -exp (-κ * s) / κ) (exp (-κ * x)) x := by
    intro x _
    have h0 : HasDerivAt (fun s : ℝ ↦ -κ * s) (-κ) x := by
      simpa using (hasDerivAt_id x).const_mul (-κ)
    convert ((h0.exp).neg).div_const κ using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((by fun_prop : Continuous
    (fun s ↦ exp (-κ * s))).intervalIntegrable 0 t)]
  simp only [mul_zero, exp_zero]
  field_simp
  ring

/-- 13.13 (11): (1−e^{−x})/x is strictly decreasing on (0,∞) (exp is strictly convex). -/
theorem one_sub_exp_div_strictAnti {u w : ℝ} (hu : 0 < u) (huw : u < w) :
    (1 - exp (-w)) / w < (1 - exp (-u)) / u := by
  have h := strictConvexOn_exp.secant_strict_mono (a := 0) (x := -w) (y := -u) (mem_univ _)
    (mem_univ _) (mem_univ _) (by linarith) (by linarith) (by linarith)
  simp only [exp_zero, sub_zero] at h
  have hw : 0 < w := hu.trans huw
  rw [div_neg, div_neg, neg_lt_neg_iff] at h
  rw [show (1 - exp (-w)) / w = -((exp (-w) - 1) / w) by ring,
    show (1 - exp (-u)) / u = -((exp (-u) - 1) / u) by ring, neg_lt_neg_iff]
  linarith

/-- 13.13 (11): with cue presence P>0, companion Q>0, a=η_bH/τ>0, the compound/alone ratio
P²/(P²+Q²)·(1−e^{−a(P²+Q²)})/(1−e^{−aP²}) lies strictly between P²/(P²+Q²) and 1. -/
theorem overshadow_ratio {P Q c : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hc : 0 < c) :
    let r := P ^ 2 / (P ^ 2 + Q ^ 2) * ((1 - exp (-c * (P ^ 2 + Q ^ 2))) / (1 - exp (-c * P ^ 2)))
    P ^ 2 / (P ^ 2 + Q ^ 2) < r ∧ r < 1 := by
  intro r
  have hP2 : 0 < P ^ 2 := by positivity
  have hS : 0 < P ^ 2 + Q ^ 2 := by positivity
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hd1 : 0 < 1 - exp (-c * P ^ 2) := by
    have : exp (-c * P ^ 2) < 1 := by
      rw [← exp_zero]; exact exp_lt_exp.mpr (by nlinarith)
    linarith
  have hlt : exp (-c * (P ^ 2 + Q ^ 2)) < exp (-c * P ^ 2) := exp_lt_exp.mpr (by nlinarith)
  constructor
  · have : 1 < (1 - exp (-c * (P ^ 2 + Q ^ 2))) / (1 - exp (-c * P ^ 2)) := by
      rw [one_lt_div hd1]; linarith
    have hpos : 0 < P ^ 2 / (P ^ 2 + Q ^ 2) := by positivity
    calc P ^ 2 / (P ^ 2 + Q ^ 2) = P ^ 2 / (P ^ 2 + Q ^ 2) * 1 := (mul_one _).symm
      _ < r := mul_lt_mul_of_pos_left this hpos
  · have h := one_sub_exp_div_strictAnti (u := c * P ^ 2) (w := c * (P ^ 2 + Q ^ 2))
      (by positivity) (by nlinarith)
    rw [show -(c * P ^ 2) = -c * P ^ 2 by ring,
      show -(c * (P ^ 2 + Q ^ 2)) = -c * (P ^ 2 + Q ^ 2) by ring] at h
    have hcS : 0 < c * (P ^ 2 + Q ^ 2) := by positivity
    have hcP : 0 < c * P ^ 2 := by positivity
    rw [div_lt_div_iff₀ hcS hcP] at h
    simp only [r]
    rw [div_mul_div_comm, div_lt_one (by positivity)]
    nlinarith

/-- 13.13 (11): the limiting own bank τKP/(P²+Q²) has derivative τK(Q²−P²)/(P²+Q²)² in P. -/
theorem limiting_bank_deriv (τ K Q P : ℝ) (hQ : 0 < Q) :
    HasDerivAt (fun P ↦ τ * K * P / (P ^ 2 + Q ^ 2)) (τ * K * (Q ^ 2 - P ^ 2) / (P ^ 2 + Q ^ 2) ^ 2)
      P := by
  have hS : P ^ 2 + Q ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun P ↦ τ * K * P) (τ * K) P := by
    simpa using (hasDerivAt_id P).const_mul (τ * K)
  have h2 : HasDerivAt (fun P ↦ P ^ 2 + Q ^ 2) (2 * P) P := by
    simpa using (hasDerivAt_pow 2 P).add_const (Q ^ 2)
  convert h1.div h2 hS using 1
  field_simp
  ring

/-! ### The delay integral -/

/-- 13.13 (12): the delay comparison's integrand e^{−λs−χe^{−2λs}}. -/
def delayKernel (lam χ s : ℝ) : ℝ := exp (-lam * s - χ * exp (-2 * lam * s))

/-- 13.13 (12): ∫_0^xe^{−y²}dy, so that erf(x)=(2/√π)gaussIntegral x. -/
def gaussIntegral (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x, exp (-y ^ 2)

/-- 13.13 (12): erf(x)=(2/√π)∫_0^xe^{−y²}dy. -/
def gaussErf (x : ℝ) : ℝ := 2 / sqrt π * gaussIntegral x

/-- 13.13 (12): for χ>0, ∫_d^{d+L}e^{−λs−χe^{−2λs}}ds=√π/(2λ√χ)[erf(√χe^{−λd})−erf(√χe^{−λ(d+L)})]
(substitution y=√χe^{−λs}). -/
theorem delay_integral_erf {lam χ d L : ℝ} (hlam : 0 < lam) (hχ : 0 < χ) :
    ∫ s in d..d + L, delayKernel lam χ s =
      sqrt π / (2 * lam * sqrt χ) *
        (gaussErf (sqrt χ * exp (-lam * d)) - gaussErf (sqrt χ * exp (-lam * (d + L)))) := by
  have hsχ : 0 < sqrt χ := sqrt_pos.mpr hχ
  have hsπ : 0 < sqrt π := sqrt_pos.mpr pi_pos
  set φ : ℝ → ℝ := fun s ↦ sqrt χ * exp (-lam * s)
  have hφ : ∀ x ∈ uIcc d (d + L), HasDerivAt φ (-lam * (sqrt χ * exp (-lam * x))) x := by
    intro x _
    have h0 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    convert (h0.exp).const_mul (sqrt χ) using 1
    ring
  have hcomp := intervalIntegral.integral_comp_mul_deriv (g := fun y ↦ exp (-y ^ 2)) hφ
    ((by fun_prop : Continuous (fun x ↦ -lam * (sqrt χ * exp (-lam * x)))).continuousOn)
    (by fun_prop)
  have hkey : ∀ s, delayKernel lam χ s =
      -(1 / (lam * sqrt χ)) *
        (((fun y ↦ exp (-y ^ 2)) ∘ φ) s * (-lam * (sqrt χ * exp (-lam * s)))) := by
    intro s
    simp only [delayKernel, Function.comp, φ]
    have h2 : (sqrt χ * exp (-lam * s)) ^ 2 = χ * exp (-2 * lam * s) := by
      rw [mul_pow, sq_sqrt hχ.le, sq, ← exp_add]; ring_nf
    rw [h2, show -lam * s - χ * exp (-2 * lam * s) = -(χ * exp (-2 * lam * s)) + -lam * s by ring,
      exp_add]
    field_simp
  have hf : Continuous (fun y : ℝ ↦ exp (-y ^ 2)) := by fun_prop
  have hint : ∀ a b, IntervalIntegrable (fun y : ℝ ↦ exp (-y ^ 2)) volume a b :=
    fun a b ↦ hf.intervalIntegrable a b
  rw [intervalIntegral.integral_congr (fun s _ ↦ hkey s), intervalIntegral.integral_const_mul,
    hcomp]
  simp only [gaussErf, gaussIntegral, φ]
  rw [← intervalIntegral.integral_interval_sub_left (hint 0 (sqrt χ * exp (-lam * (d + L))))
    (hint 0 (sqrt χ * exp (-lam * d)))]
  field_simp
  ring

/-- 13.13 (12)–(13): the delay derivative of ∫_d^{d+L}e^{−λs−χe^{−2λs}}ds is the integrand's change
g(d+L)−g(d). -/
theorem delay_integral_hasDerivAt (lam χ L d : ℝ) :
    HasDerivAt (fun d ↦ ∫ s in d..d + L, delayKernel lam χ s)
      (delayKernel lam χ (d + L) - delayKernel lam χ d) d := by
  have hc : Continuous (delayKernel lam χ) := by unfold delayKernel; fun_prop
  have h1 : HasDerivAt (fun d ↦ ∫ s in (0:ℝ)..d + L, delayKernel lam χ s)
      (delayKernel lam χ (d + L)) d :=
    HasDerivAt.comp_add_const d L (hc.integral_hasStrictDerivAt 0 (d + L)).hasDerivAt
  have h2 : HasDerivAt (fun d ↦ ∫ s in (0:ℝ)..d, delayKernel lam χ s) (delayKernel lam χ d) d :=
    (hc.integral_hasStrictDerivAt 0 d).hasDerivAt
  have hfun : (fun d ↦ ∫ s in d..d + L, delayKernel lam χ s) =
      fun d ↦ (∫ s in (0:ℝ)..d + L, delayKernel lam χ s) -
        ∫ s in (0:ℝ)..d, delayKernel lam χ s := by
    funext d
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [hfun]
  exact h1.sub h2

/-- 13.13 (13): the kernel's logarithmic derivative is λ(2χe^{−2λs}−1). -/
theorem delayKernel_hasDerivAt (lam χ s : ℝ) :
    HasDerivAt (delayKernel lam χ) (delayKernel lam χ s * (lam * (2 * χ * exp (-2 * lam * s) - 1)))
      s := by
  have h0 : HasDerivAt (fun s : ℝ ↦ -lam * s - χ * exp (-2 * lam * s))
      (-lam - χ * (exp (-2 * lam * s) * (-2 * lam))) s := by
    have ha : HasDerivAt (fun s : ℝ ↦ -2 * lam * s) (-2 * lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * lam)
    have hb : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-lam)
    exact hb.sub ((ha.exp).const_mul χ)
  rw [show delayKernel lam χ = fun s ↦ exp (-lam * s - χ * exp (-2 * lam * s)) from rfl]
  convert h0.exp using 1
  ring

/-- 13.13 (13): if 2χe^{−2λd}<1 the delay integral strictly decreases at d; if 2χe^{−2λ(d+L)}>1 it
strictly increases (λ,L>0). -/
theorem delay_sign {lam χ d L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    (2 * χ * exp (-2 * lam * d) < 1 → delayKernel lam χ (d + L) - delayKernel lam χ d < 0) ∧
    (1 < 2 * χ * exp (-2 * lam * (d + L)) →
      0 < delayKernel lam χ (d + L) - delayKernel lam χ d) := by
  have hc : Continuous (delayKernel lam χ) := by unfold delayKernel; fun_prop
  have hpos : ∀ s, 0 < delayKernel lam χ s := fun s ↦ exp_pos _
  constructor
  · intro h
    have hanti : StrictAntiOn (delayKernel lam χ) (Icc d (d + L)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(delayKernel_hasDerivAt lam χ x).deriv]
      apply mul_neg_of_pos_of_neg (hpos x)
      apply mul_neg_of_pos_of_neg hlam
      have : exp (-2 * lam * x) ≤ exp (-2 * lam * d) := exp_le_exp.mpr (by nlinarith [hx.1])
      have hχ : 2 * χ * exp (-2 * lam * x) ≤ max 0 (2 * χ * exp (-2 * lam * d)) := by
        rcases le_or_gt 0 χ with hχ0 | hχ0
        · exact (by nlinarith [exp_pos (-2 * lam * x)] : 2 * χ * exp (-2 * lam * x) ≤
            2 * χ * exp (-2 * lam * d)).trans (le_max_right _ _)
        · exact (by nlinarith [exp_pos (-2 * lam * x)] : 2 * χ * exp (-2 * lam * x) ≤ 0).trans
            (le_max_left _ _)
      have : max 0 (2 * χ * exp (-2 * lam * d)) < 1 := max_lt (by norm_num) h
      linarith
    have := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith
  · intro h
    have hmono : StrictMonoOn (delayKernel lam χ) (Icc d (d + L)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(delayKernel_hasDerivAt lam χ x).deriv]
      apply mul_pos (hpos x)
      apply mul_pos hlam
      have he : exp (-2 * lam * (d + L)) ≤ exp (-2 * lam * x) :=
        exp_le_exp.mpr (by nlinarith [hx.2])
      have hχ : 0 < χ := by
        by_contra hneg
        have hneg' := not_lt.mp hneg
        nlinarith [exp_pos (-2 * lam * (d + L))]
      nlinarith
    have := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith

/-- 13.13 (13): the fading-credit bounds e^{−χe^{−2λd}}·e^{−λd}(1−e^{−λL})/λ ≤ ∫_d^{d+L}g ≤
e^{−λd}(1−e^{−λL})/λ (χ ≥ 0, λ>0, L ≥ 0). -/
theorem delay_bounds {lam χ d L : ℝ} (hlam : 0 < lam) (hχ : 0 ≤ χ) (hL : 0 ≤ L) :
    exp (-χ * exp (-2 * lam * d)) * (exp (-lam * d) * (1 - exp (-lam * L)) / lam) ≤
      ∫ s in d..d + L, delayKernel lam χ s ∧
    ∫ s in d..d + L, delayKernel lam χ s ≤ exp (-lam * d) * (1 - exp (-lam * L)) / lam := by
  have hdL : d ≤ d + L := by linarith
  have hexpint : ∫ s in d..d + L, exp (-lam * s) = exp (-lam * d) * (1 - exp (-lam * L)) / lam := by
    have hder : ∀ x ∈ uIcc d (d + L),
        HasDerivAt (fun s ↦ -exp (-lam * s) / lam) (exp (-lam * x)) x := by
      intro x _
      have h0 : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) x := by
        simpa using (hasDerivAt_id x).const_mul (-lam)
      convert ((h0.exp).neg).div_const lam using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous (fun s : ℝ ↦ exp (-lam * s))).intervalIntegrable _ _)]
    rw [show -lam * (d + L) = -lam * d + -lam * L by ring, exp_add]
    field_simp
    ring
  have hc : Continuous (delayKernel lam χ) := by unfold delayKernel; fun_prop
  have hk : ∀ s ∈ Icc d (d + L), exp (-χ * exp (-2 * lam * d)) * exp (-lam * s) ≤
      delayKernel lam χ s ∧ delayKernel lam χ s ≤ exp (-lam * s) := by
    intro s hs
    simp only [delayKernel]
    rw [sub_eq_add_neg, exp_add]
    have he : exp (-2 * lam * s) ≤ exp (-2 * lam * d) := exp_le_exp.mpr (by nlinarith [hs.1])
    constructor
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply exp_le_exp.mpr
      nlinarith
    · have : exp (-(χ * exp (-2 * lam * s))) ≤ 1 := by
        rw [exp_le_one_iff]; nlinarith [exp_pos (-2 * lam * s)]
      nlinarith [exp_pos (-lam * s)]
  constructor
  · rw [← hexpint, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hdL
      ((by fun_prop : Continuous (fun s : ℝ ↦
        exp (-χ * exp (-2 * lam * d)) * exp (-lam * s))).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) (fun s hs ↦ (hk s hs).1)
  · rw [← hexpint]
    exact intervalIntegral.integral_mono_on hdL (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun s : ℝ ↦ exp (-lam * s))).intervalIntegrable _ _)
      (fun s hs ↦ (hk s hs).2)

/-! ### Scalar closure of a linear read -/

/-- 13.13 (14): a read's drift factors through the projected surprise for all surprises exactly when
it is constant on every fiber of the projection (ℓ≠0). -/
theorem closure_iff_fibres {n : ℕ} (ℓ : Fin n → ℝ) (hℓ : ℓ ≠ 0) (G : (Fin n → ℝ) → ℝ) :
    (∃ kt : ℝ → ℝ, ∀ z, G z = kt (∑ b, ℓ b * z b)) ↔
      ∀ z z', ∑ b, ℓ b * z b = ∑ b, ℓ b * z' b → G z = G z' := by
  constructor
  · rintro ⟨kt, hkt⟩ z z' h
    rw [hkt z, hkt z', h]
  · intro h
    obtain ⟨b0, hb0⟩ := Function.ne_iff.mp hℓ
    simp only [Pi.zero_apply] at hb0
    refine ⟨fun y ↦ G (Pi.single b0 (y / ℓ b0)), fun z ↦ h _ _ ?_⟩
    conv_rhs => rw [Finset.sum_eq_single b0 (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [Pi.single_eq_same]
    field_simp

/-- 13.13 (15): a linear functional Σ_bℓ_bη_bz_b factors through Σ_bℓ_bz_b (ℓ≠0) exactly when all
element rates in the read's support coincide: ℓ_bη_b=η_ℓℓ_b for one η_ℓ. -/
theorem identity_closure_iff {n : ℕ} (ℓ η : Fin n → ℝ) (hℓ : ℓ ≠ 0) :
    (∃ kt : ℝ → ℝ, ∀ z : Fin n → ℝ, ∑ b, ℓ b * η b * z b = kt (∑ b, ℓ b * z b)) ↔
      ∃ ηl : ℝ, ∀ b, ℓ b * η b = ηl * ℓ b := by
  constructor
  · rintro ⟨kt, hkt⟩
    obtain ⟨b0, hb0⟩ := Function.ne_iff.mp hℓ
    simp only [Pi.zero_apply] at hb0
    refine ⟨η b0, fun b ↦ ?_⟩
    have h0 := hkt 0
    have h1 := hkt ((Pi.single b 1 : Fin n → ℝ) - Pi.single b0 (ℓ b / ℓ b0))
    have hz : ∑ c, ℓ c * (Pi.single b 1 - Pi.single b0 (ℓ b / ℓ b0) : Fin n → ℝ) c = 0 := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (by simp),
        Finset.sum_eq_single b0 (fun c _ hc ↦ by simp [hc]) (by simp)]
      simp only [Pi.single_eq_same]
      field_simp
      ring
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
    rw [hz, ← h0] at h1
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h1
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (by simp),
      Finset.sum_eq_single b0 (fun c _ hc ↦ by simp [hc]) (by simp)] at h1
    simp only [Pi.single_eq_same, mul_one] at h1
    field_simp at h1
    linarith
  · rintro ⟨ηl, h⟩
    refine ⟨fun y ↦ ηl * y, fun z ↦ ?_⟩
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [h b]; ring

end
end MindFormal
