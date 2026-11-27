import MindFormal.Chapters.Ch07.CouplingReads
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.28 paragraph 6: keeping the measured quantity. The residue of rectangular presentations is a
finite sum of exponentially aged terms; no such sum is a power of age, and taking logarithms does
not change that; a Gamma population mean of strengths is a difference of two powers; averaging
after the normalization is not normalizing the average; a log-logistic threshold gives the logistic
read; the practice latency and the savings ratio are explicit. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Real
open scoped NNReal BigOperators Topology

/-! ### (RC8.12): the residue of rectangular presentations -/

/-- 12.28 (RC8.12): the indicator of a rectangle [a,b) is interval integrable. -/
theorem rect_intervalIntegrable (a b c d : ℝ) :
    IntervalIntegrable (fun w : ℝ ↦ if a ≤ w ∧ w < b then (1:ℝ) else 0) volume c d :=
  (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
    (Measurable.ite (measurableSet_Ici.inter measurableSet_Iio) measurable_const
      measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun w ↦ by dsimp only; split_ifs <;> simp)

/-- 12.28 (RC8.12): one rectangle [a,b) seen from t ≥ b through D4's kernel:
λ∫_0^t e^{−λ(t−w)}1[a ≤ w<b]dw=e^{−λ(t−b)}−e^{−λ(t−a)}. -/
theorem rect_kernel {lam a b t : ℝ} (hlam : lam ≠ 0) (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) :
    lam * ∫ w in (0:ℝ)..t, exp (-lam * (t - w)) * (if a ≤ w ∧ w < b then 1 else 0) =
      exp (-lam * (t - b)) - exp (-lam * (t - a)) := by
  have hi : ∀ c d, IntervalIntegrable (fun w ↦ exp (-lam * (t - w)) *
      (if a ≤ w ∧ w < b then (1:ℝ) else 0)) volume c d := fun c d ↦
    (rect_intervalIntegrable a b c d).continuousOn_mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (hi 0 a) (hi a t),
    ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b) (hi a b) (hi b t)]
  have h1 : ∫ w in (0:ℝ)..a, exp (-lam * (t - w)) * (if a ≤ w ∧ w < b then (1:ℝ) else 0) = 0 := by
    rw [integral_congr_Ico ha (g := fun _ ↦ 0) (fun w hw ↦ by
      simp [not_le.2 hw.2])]
    simp
  have h3 : ∫ w in b..t, exp (-lam * (t - w)) * (if a ≤ w ∧ w < b then (1:ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) (fun w hw ↦ by
      rw [uIcc_of_le hbt] at hw
      simp [not_lt.2 hw.1])]
    simp
  have h2 : ∫ w in a..b, exp (-lam * (t - w)) * (if a ≤ w ∧ w < b then (1:ℝ) else 0) =
      ∫ w in a..b, exp (-lam * (t - w)) := by
    refine integral_congr_Ico hab fun w hw ↦ ?_
    simp [hw.1, hw.2]
  rw [h1, h3, h2, zero_add, add_zero]
  have hd : ∀ w ∈ uIcc a b, HasDerivAt (fun w ↦ exp (-lam * (t - w)) / lam)
      (exp (-lam * (t - w))) w := by
    intro w _
    have := ((((hasDerivAt_id' w).const_sub t).const_mul (-lam)).exp).div_const lam
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
    (by fun_prop) _ _)]
  field_simp

/-- 12.28 (RC8.12): a trace starting at zero and solving D4 along a sum of rectangular presentations
of heights x_h, lengths L_h ≥ 0 and ending times t_h ≤ t (starting at or after 0) is
Σ_hx_h(1−e^{−λL_h})e^{−λ(t−t_h)}. -/
theorem rect_trace {m : ℕ} {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 ≤ t) (xs Ls ts : Fin m → ℝ)
    (hstart : ∀ h, 0 ≤ ts h - Ls h) (hL : ∀ h, 0 ≤ Ls h) (hend : ∀ h, ts h ≤ t) (r : ℝ → ℝ)
    (hr : ContinuousOn r (Icc 0 t)) (hr0 : r 0 = 0)
    (heq : ∀ s ∈ Icc 0 t, r s = r 0 + ∫ w in (0:ℝ)..s, lam * ((∑ h, xs h *
      (if ts h - Ls h ≤ w ∧ w < ts h then 1 else 0)) - r w)) :
    r t = ∑ h, xs h * (1 - exp (-lam * Ls h)) * exp (-lam * (t - ts h)) := by
  have hx : IntervalIntegrable (fun w ↦ ∑ h, xs h *
      (if ts h - Ls h ≤ w ∧ w < ts h then (1:ℝ) else 0)) volume 0 t :=
    by
      convert IntervalIntegrable.sum Finset.univ fun h _ ↦
        (rect_intervalIntegrable (ts h - Ls h) (ts h) 0 t).const_mul (xs h) using 1
      funext w; simp [Finset.sum_apply]
  rw [trace_retention ht _ r hx hr heq, hr0, zero_mul, zero_add]
  have hterm : ∀ h, IntervalIntegrable (fun w ↦ exp (-lam * (t - w)) * (xs h *
      (if ts h - Ls h ≤ w ∧ w < ts h then (1:ℝ) else 0))) volume 0 t := fun h ↦
    ((rect_intervalIntegrable _ _ 0 t).const_mul (xs h)).continuousOn_mul (by fun_prop)
  rw [show (fun w ↦ exp (-lam * (t - w)) * ∑ h, xs h *
      (if ts h - Ls h ≤ w ∧ w < ts h then (1:ℝ) else 0)) = fun w ↦ ∑ h, exp (-lam * (t - w)) *
        (xs h * (if ts h - Ls h ≤ w ∧ w < ts h then (1:ℝ) else 0)) by
      funext w; rw [Finset.mul_sum],
    intervalIntegral.integral_finsetSum fun h _ ↦ hterm h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hk := rect_kernel hlam (hstart h) (by linarith [hL h]) (hend h)
  have : ∫ w in (0:ℝ)..t, exp (-lam * (t - w)) * (xs h *
      (if ts h - Ls h ≤ w ∧ w < ts h then (1:ℝ) else 0)) = xs h * ∫ w in (0:ℝ)..t,
        exp (-lam * (t - w)) * (if ts h - Ls h ≤ w ∧ w < ts h then (1:ℝ) else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext w; ring
  rw [this, show lam * (xs h * ∫ w in (0:ℝ)..t, exp (-lam * (t - w)) *
      (if ts h - Ls h ≤ w ∧ w < ts h then (1:ℝ) else 0)) = xs h * (lam * ∫ w in (0:ℝ)..t,
        exp (-lam * (t - w)) * (if ts h - Ls h ≤ w ∧ w < ts h then (1:ℝ) else 0)) by ring, hk]
  rw [show -lam * (t - (ts h - Ls h)) = -lam * (t - ts h) + -lam * Ls h by ring, exp_add]
  ring

/-! ### Exponential ages are not power ages -/

/-- 12.28: a power of age times an exponential of the same age tends to zero. -/
theorem tendsto_shift_rpow_mul_exp {a p lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦ (t - a) ^ p * exp (-lam * t)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p lam hlam).comp
    (tendsto_atTop_add_const_right atTop (-a) tendsto_id)
  have h2 := h.const_mul (exp (-lam * a))
  rw [mul_zero] at h2
  refine h2.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp, id]
  rw [show -lam * t = -lam * (t + -a) + -lam * a by ring, exp_add, sub_eq_add_neg]
  ring

/-- 12.28 (RC8.12): no finite sum of exponentially aged terms equals a sum of positive powers of age
over all large ages: the first decays exponentially, the second algebraically. -/
theorem exp_sum_ne_power_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (c lam : ι → ℝ)
    (hlam : ∀ i, 0 < lam i) (Γ d tt : κ → ℝ) (hΓ : ∀ k, 0 < Γ k) (k0 : κ)
    (t0 : ℝ) :
    ¬ ∀ t, t0 ≤ t → ∑ i, c i * exp (-lam i * t) = ∑ k, Γ k * (t - tt k) ^ (-d k) := by
  intro h
  have hlim : Tendsto (fun t ↦ (t - tt k0) ^ d k0 * ∑ i, c i * exp (-lam i * t)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (s := Finset.univ) (f := fun i t ↦ c i *
      ((t - tt k0) ^ d k0 * exp (-lam i * t))) (a := fun _ ↦ 0)
      (fun i _ ↦ by simpa using (tendsto_shift_rpow_mul_exp (a := tt k0) (p := d k0)
        (hlam i)).const_mul (c i))
    simp only [Finset.sum_const_zero] at this
    refine this.congr' (Eventually.of_forall fun t ↦ ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlow : ∀ᶠ t in atTop, Γ k0 ≤ (t - tt k0) ^ d k0 * ∑ i, c i * exp (-lam i * t) := by
    have hbig : ∀ᶠ t in atTop, t0 ≤ t ∧ ∀ k, tt k < t := by
      refine (eventually_ge_atTop t0).and (Filter.eventually_all.2 fun k ↦ eventually_gt_atTop _)
    filter_upwards [hbig] with t ⟨ht0, htt⟩
    rw [h t ht0, Finset.mul_sum]
    have hpos : 0 < t - tt k0 := sub_pos.2 (htt k0)
    calc Γ k0 = (t - tt k0) ^ d k0 * (Γ k0 * (t - tt k0) ^ (-d k0)) := by
          rw [Real.rpow_neg hpos.le]; field_simp
      _ ≤ ∑ k, (t - tt k0) ^ d k0 * (Γ k * (t - tt k) ^ (-d k)) :=
          Finset.single_le_sum (f := fun k ↦ (t - tt k0) ^ d k0 * (Γ k * (t - tt k) ^ (-d k)))
            (fun k _ ↦ mul_nonneg (Real.rpow_nonneg hpos.le _)
              (mul_nonneg (hΓ k).le (Real.rpow_nonneg (sub_pos.2 (htt k)).le _)))
            (Finset.mem_univ k0)
  have := ge_of_tendsto hlim hlow
  linarith [hΓ k0]

/-! ### The Gamma population mean of a rectangle's residue -/

/-- 12.28: with a Gamma distribution (shape k, rate a) of trace rates, a rectangle of height x and
length L ended an age s ago leaves the mean residue x[(a/(a+s))^k−(a/(a+s+L))^k]. -/
theorem gamma_rect_mean {k a s L x : ℝ} (hk : 0 < k) (ha : 0 < a) (hs : 0 ≤ s) (hL : 0 ≤ L) :
    ∫ lam in Ioi (0:ℝ), x * (1 - exp (-lam * L)) * exp (-lam * s) * gammaDensity k a lam =
      x * ((a / (a + s)) ^ k - (a / (a + (s + L))) ^ k) := by
  have h1 := gamma_laplace hk ha hs
  have h2 := gamma_laplace hk ha (add_nonneg hs hL)
  have i1 := integrableOn_of_integral_ne_zero (h1 ▸ (by positivity : (0:ℝ) < _).ne' :
    ∫ z in Ioi (0:ℝ), exp (-(z * s)) * gammaDensity k a z ≠ 0)
  have i2 := integrableOn_of_integral_ne_zero (h2 ▸ (by positivity : (0:ℝ) < _).ne' :
    ∫ z in Ioi (0:ℝ), exp (-(z * (s + L))) * gammaDensity k a z ≠ 0)
  have : (fun lam ↦ x * (1 - exp (-lam * L)) * exp (-lam * s) * gammaDensity k a lam) =
      fun lam ↦ x * (exp (-(lam * s)) * gammaDensity k a lam) -
        x * (exp (-(lam * (s + L))) * gammaDensity k a lam) := by
    funext lam
    rw [show -(lam * (s + L)) = -lam * L + -lam * s by ring, exp_add,
      show -(lam * s) = -lam * s by ring]
    ring
  rw [this, integral_sub (i1.const_mul x) (i2.const_mul x), integral_const_mul,
    integral_const_mul, h1, h2]
  ring

/-! ### Averaging after the normalization -/

/-- 12.28: for a nondegenerate two-point distribution of support, E log S < log E S and
E[S/(S+𝒢₀)] < E S/(E S+𝒢₀): averaging recall after the normalization is not the normalization of
the averaged strength. -/
theorem two_point_jensen {S1 S2 p G : ℝ} (h1 : 0 < S1) (h2 : 0 < S2) (h12 : S1 ≠ S2)
    (hp0 : 0 < p) (hp1 : p < 1) (hG : 0 < G) :
    p * log S1 + (1 - p) * log S2 < log (p * S1 + (1 - p) * S2) ∧
    p * (S1 / (S1 + G)) + (1 - p) * (S2 / (S2 + G)) <
      (p * S1 + (1 - p) * S2) / ((p * S1 + (1 - p) * S2) + G) := by
  constructor
  · have := strictConcaveOn_log_Ioi.2 (mem_Ioi.2 h1) (mem_Ioi.2 h2) h12 hp0
      (by linarith : 0 < 1 - p) (by ring)
    simpa [smul_eq_mul] using this
  · have hm : 0 < p * S1 + (1 - p) * S2 := by nlinarith
    have hq : 0 < 1 - p := by linarith
    have hsq : 0 < (S1 - S2) ^ 2 := by
      have : S1 - S2 ≠ 0 := sub_ne_zero.2 h12
      positivity
    have key : (p * S1 + (1 - p) * S2) / ((p * S1 + (1 - p) * S2) + G) -
        (p * (S1 / (S1 + G)) + (1 - p) * (S2 / (S2 + G))) =
        G * p * (1 - p) * (S1 - S2) ^ 2 /
          ((S1 + G) * (S2 + G) * ((p * S1 + (1 - p) * S2) + G)) := by
      field_simp
      ring
    have : 0 < G * p * (1 - p) * (S1 - S2) ^ 2 /
        ((S1 + G) * (S2 + G) * ((p * S1 + (1 - p) * S2) + G)) := by positivity
    linarith

/-! ### The logistic read -/

/-- 12.28: a log-logistic support threshold gives the logistic read of log support:
S^k/(S^k+Θ₀^k)=1/(1+e^{−k(log S−log Θ₀)}). -/
theorem loglogistic_read {S Θ0 k : ℝ} (hS : 0 < S) (hΘ : 0 < Θ0) :
    S ^ k / (S ^ k + Θ0 ^ k) = 1 / (1 + exp (-k * (log S - log Θ0))) := by
  have hSk : 0 < S ^ k := Real.rpow_pos_of_pos hS k
  have hΘk : 0 < Θ0 ^ k := Real.rpow_pos_of_pos hΘ k
  have he : exp (-k * (log S - log Θ0)) = Θ0 ^ k / S ^ k := by
    rw [Real.rpow_def_of_pos hS, Real.rpow_def_of_pos hΘ, ← exp_sub]
    congr 1; ring
  rw [he]
  field_simp

/-- 12.28: in the corner the support threshold is crossed exactly when the support reaches it:
Γ₀[Θ/(Θ+𝒢₀)−g]₊ ≤ Γ₀[S/(S+𝒢₀)−g] iff Θ ≤ S, for S/(S+𝒢₀)>g. -/
theorem support_threshold_iff {Γ0 G0 g Θ S : ℝ} (hΓ0 : 0 < Γ0) (hG0 : 0 < G0) (hΘ : 0 < Θ)
    (hS : 0 < S) (hT : g < S / (S + G0)) :
    max (Γ0 * (Θ / (Θ + G0) - g)) 0 ≤ Γ0 * (S / (S + G0) - g) ↔ Θ ≤ S := by
  have hpos : 0 < Γ0 * (S / (S + G0) - g) := mul_pos hΓ0 (by linarith)
  rw [max_le_iff, and_iff_left hpos.le]
  rw [mul_le_mul_iff_of_pos_left hΓ0, sub_le_sub_iff_right,
    div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-! ### Savings -/

/-- 12.28: the steady exponential row reaches a criterion W_crit<W∞ from W₀ ≤ W_crit after
Ω⁻¹log[(W∞−W₀)/(W∞−W_crit)]; first learning from zero takes Ω⁻¹log[W∞/(W∞−W_crit)], relearning
from a retained W_ret takes Ω⁻¹log[(W∞−W_ret)/(W∞−W_crit)], and the savings ratio is
−log(1−W_ret/W∞)/log[W∞/(W∞−W_crit)]. -/
theorem savings_time {Ω Winf Wcrit W0 : ℝ} (hΩ : 0 < Ω) (hcrit : Wcrit < Winf)
    (h0 : W0 ≤ Wcrit) :
    let H := Ω⁻¹ * log ((Winf - W0) / (Winf - Wcrit))
    0 ≤ H ∧ Winf + (W0 - Winf) * exp (-Ω * H) = Wcrit ∧
      ∀ t, 0 ≤ t → t < H → Winf + (W0 - Winf) * exp (-Ω * t) < Wcrit := by
  intro H
  have hd : 0 < Winf - Wcrit := by linarith
  have hn : 0 < Winf - W0 := by linarith
  have hratio : 1 ≤ (Winf - W0) / (Winf - Wcrit) := by rw [le_div_iff₀ hd]; linarith
  have hH : -Ω * H = log ((Winf - Wcrit) / (Winf - W0)) := by
    simp only [H]
    rw [show -Ω * (Ω⁻¹ * log ((Winf - W0) / (Winf - Wcrit))) =
      -log ((Winf - W0) / (Winf - Wcrit)) by field_simp, ← Real.log_inv, inv_div]
  refine ⟨mul_nonneg (inv_nonneg.2 hΩ.le) (Real.log_nonneg hratio), ?_, fun t ht htH ↦ ?_⟩
  · rw [hH, exp_log (by positivity)]
    field_simp
    ring
  · have hlt : -Ω * H < -Ω * t := by nlinarith
    have he : exp (-Ω * H) < exp (-Ω * t) := exp_lt_exp.2 hlt
    rw [hH, exp_log (by positivity)] at he
    have : (W0 - Winf) * exp (-Ω * t) < (W0 - Winf) * ((Winf - Wcrit) / (Winf - W0)) :=
      mul_lt_mul_of_neg_left he (by linarith)
    have hq : (W0 - Winf) * ((Winf - Wcrit) / (Winf - W0)) = -(Winf - Wcrit) := by
      field_simp; ring
    linarith

/-- 12.28: the savings ratio (H_first−H_relearn)/H_first=−log(1−W_ret/W∞)/log[W∞/(W∞−W_crit)]. -/
theorem savings_ratio {Ω Winf Wcrit Wret : ℝ} (hΩ : 0 < Ω) (hcrit : Wcrit < Winf)
    (hc0 : 0 < Wcrit) :
    let Hfirst := Ω⁻¹ * log ((Winf - 0) / (Winf - Wcrit))
    let Hrelearn := Ω⁻¹ * log ((Winf - Wret) / (Winf - Wcrit))
    Wret < Winf → (Hfirst - Hrelearn) / Hfirst =
      -log (1 - Wret / Winf) / log (Winf / (Winf - Wcrit)) := by
  intro Hfirst Hrelearn hret
  have hW : 0 < Winf := by linarith
  have hd : 0 < Winf - Wcrit := by linarith
  have hr : 0 < Winf - Wret := by linarith
  have hlog : 0 < log (Winf / (Winf - Wcrit)) :=
    Real.log_pos (by rw [lt_div_iff₀ hd]; linarith)
  simp only [Hfirst, Hrelearn, sub_zero]
  rw [Real.log_div hr.ne' hd.ne', Real.log_div hW.ne' hd.ne',
    show 1 - Wret / Winf = (Winf - Wret) / Winf by field_simp, Real.log_div hr.ne' hW.ne']
  rw [Real.log_div hW.ne' hd.ne'] at hlog
  field_simp
  ring

/-! ### Practice time -/

/-- 12.28: from rest with a held target 𝒯>α>0 the reference activity 𝒯(1−e^{−νt}) first reaches α
at H_hit=ν⁻¹log[𝒯/(𝒯−α)]; with 𝒯 ≤ α it never does. -/
theorem latency_formula {ν T α : ℝ} (hν : 0 < ν) (hα : 0 < α) :
    (α < T → 0 < ν⁻¹ * log (T / (T - α)) ∧
      T * (1 - exp (-ν * (ν⁻¹ * log (T / (T - α))))) = α ∧
      ∀ t, 0 ≤ t → t < ν⁻¹ * log (T / (T - α)) → T * (1 - exp (-ν * t)) < α) ∧
    (T ≤ α → ∀ t, 0 ≤ t → T * (1 - exp (-ν * t)) < α) := by
  refine ⟨fun hT ↦ ?_, fun hT t ht ↦ ?_⟩
  · have hd : 0 < T - α := by linarith
    have hT0 : 0 < T := by linarith
    have hratio : 1 < T / (T - α) := by rw [lt_div_iff₀ hd]; linarith
    have hH : -ν * (ν⁻¹ * log (T / (T - α))) = log ((T - α) / T) := by
      rw [show -ν * (ν⁻¹ * log (T / (T - α))) = -log (T / (T - α)) by field_simp, ← Real.log_inv,
        inv_div]
    refine ⟨mul_pos (inv_pos.2 hν) (Real.log_pos hratio), ?_, fun t ht htH ↦ ?_⟩
    · rw [hH, exp_log (by positivity)]
      field_simp
      ring
    · have hlt : -ν * (ν⁻¹ * log (T / (T - α))) < -ν * t := by nlinarith
      have he := exp_lt_exp.2 hlt
      rw [hH, exp_log (by positivity)] at he
      have : T * (1 - exp (-ν * t)) < T * (1 - (T - α) / T) := by nlinarith
      have hq : T * (1 - (T - α) / T) = α := by field_simp; ring
      linarith
  · have he : 0 < exp (-ν * t) := exp_pos _
    rcases le_or_gt T 0 with h0 | h0
    · nlinarith [Real.exp_le_one_iff.2 (by nlinarith : -ν * t ≤ 0)]
    · nlinarith

/-- 12.28: the latency excess on a single learning rate. With the support S(ε)=S∞−ΔSε (ε=e^{−ΩLN}),
a fixed other load 𝒢₀ and 𝒯(ε)=S(ε)/(S(ε)+𝒢₀)−g, 𝒯(0)>α, the latency H(ε)=ν⁻¹[log𝒯(ε)−log(𝒯(ε)−α)]
satisfies |H(ε)−H(0)−cε| ≤ Cε² for small ε ≥ 0, with the nonzero leading coefficient
c=α𝒢₀ΔS/(ν𝒯(0)(𝒯(0)−α)(S∞+𝒢₀)²). -/
theorem latency_excess {ν α g G0 Sinf ΔS : ℝ} (hν : 0 < ν) (hα : 0 < α) (hG0 : 0 < G0)
    (hS : 0 < Sinf) (hT : α < Sinf / (Sinf + G0) - g) :
    let Tf : ℝ → ℝ := fun ε ↦ (Sinf - ΔS * ε) / (Sinf - ΔS * ε + G0) - g
    let lat : ℝ → ℝ := fun ε ↦ ν⁻¹ * (log (Tf ε) - log (Tf ε - α))
    ∃ ε0 > 0, ∃ C, ∀ ε ∈ Icc 0 ε0, |lat ε - lat 0 -
      α * G0 * ΔS / (ν * Tf 0 * (Tf 0 - α) * (Sinf + G0) ^ 2) * ε| ≤ C * ε ^ 2 := by
  intro Tf lat
  have hT0 : Tf 0 = Sinf / (Sinf + G0) - g := by simp [Tf]
  -- near 0 the denominators stay positive and the target stays above α
  have hcont : ContinuousAt (fun ε ↦ (Sinf - ΔS * ε + G0, Tf ε - α)) 0 := by
    refine ContinuousAt.prodMk (by fun_prop) ?_
    simp only [Tf]
    refine ((ContinuousAt.div (by fun_prop) (by fun_prop) (by simp; linarith)).sub
      continuousAt_const).sub continuousAt_const
  have hev := hcont.eventually ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
    (show (Sinf - ΔS * 0 + G0, Tf 0 - α) ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) by
      simp only [mem_prod, mem_Ioi]; rw [hT0]; constructor <;> linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ε0 := δ / 2 with hε0
  have hε0pos : 0 < ε0 := by positivity
  have hgood : ∀ ε, |ε| < δ → 0 < Sinf - ΔS * ε + G0 ∧ 0 < Tf ε - α := by
    intro ε hε
    have := hball (show dist ε 0 < δ by rwa [Real.dist_eq, sub_zero])
    exact ⟨mem_Ioi.1 this.1, mem_Ioi.1 this.2⟩
  -- the latency is smooth near every point of [0,ε0]
  have hsmooth : ∀ ε, |ε| < δ → ContDiffAt ℝ 2 lat ε := by
    intro ε hε
    obtain ⟨hden, hTα⟩ := hgood ε hε
    have hTpos : 0 < Tf ε := by linarith [hα]
    have hnum : ContDiffAt ℝ 2 (fun ε : ℝ ↦ Sinf - ΔS * ε) ε :=
      contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    have hTc : ContDiffAt ℝ 2 Tf ε := by
      simp only [Tf]
      exact (hnum.div (hnum.add contDiffAt_const) hden.ne').sub contDiffAt_const
    simp only [lat]
    exact contDiffAt_const.mul ((hTc.log hTpos.ne').sub ((hTc.sub contDiffAt_const).log hTα.ne'))
  have hC2 : ContDiffOn ℝ 2 lat (Icc 0 ε0) := fun ε hε ↦
    (hsmooth ε (by rw [abs_of_nonneg hε.1]; linarith [hε.2])).contDiffWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn
    (hC2.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc hε0pos))
  -- the derivative at 0
  have hTd : HasDerivAt Tf (-(ΔS * G0) / (Sinf + G0) ^ 2) 0 := by
    have h1 := ((hasDerivAt_id' (0:ℝ)).const_mul ΔS).const_sub Sinf
    have h2 := (h1.add_const G0)
    have h3 := (h1.div h2 (by simp; linarith)).sub_const g
    convert h3 using 1
    simp
    field_simp
    ring
  have hTα0 : 0 < Tf 0 - α := by rw [hT0]; linarith
  have hT00 : 0 < Tf 0 := by linarith
  have hlatd : HasDerivAt lat (α * G0 * ΔS / (ν * Tf 0 * (Tf 0 - α) * (Sinf + G0) ^ 2)) 0 := by
    have hl := ((hTd.log hT00.ne').sub ((hTd.sub_const α).log hTα0.ne')).const_mul ν⁻¹
    convert hl using 1
    field_simp
    ring
  have hdw : derivWithin lat (Icc 0 ε0) 0 =
      α * G0 * ΔS / (ν * Tf 0 * (Tf 0 - α) * (Sinf + G0) ^ 2) :=
    hlatd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hε0pos 0 (left_mem_Icc.2 hε0pos.le))
  refine ⟨ε0, hε0pos, C, fun ε hε ↦ ?_⟩
  have htay := taylor_mean_remainder_bound (n := 1) hε0pos.le hC2 hε (fun y hy ↦ hC y hy)
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial_zero, Nat.cast_one,
    zero_add, mul_one, sub_zero, pow_one, iteratedDerivWithin_one, hdw,
    smul_eq_mul, Real.norm_eq_abs] at htay
  rw [Nat.factorial_one, Nat.cast_one, div_one, Nat.cast_zero, zero_add, inv_one, one_mul] at htay
  convert htay using 2
  ring

/-- 12.28 (RC8.12): taking logarithms does not cure the inequality: a positive finite exponential
sum's logarithm is not the logarithm of a positive power sum over all large ages. -/
theorem log_exp_sum_ne_log_power_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (c lam : ι → ℝ)
    (hlam : ∀ i, 0 < lam i) (Γ d tt : κ → ℝ) (hΓ : ∀ k, 0 < Γ k) (k0 : κ) (t0 : ℝ)
    (hpos : ∀ t, t0 ≤ t → 0 < ∑ i, c i * exp (-lam i * t)) :
    ¬ ∀ t, t0 ≤ t → log (∑ i, c i * exp (-lam i * t)) = log (∑ k, Γ k * (t - tt k) ^ (-d k)) := by
  intro h
  apply exp_sum_ne_power_sum c lam hlam Γ d tt hΓ k0 (max t0 (Finset.univ.sup' ⟨k0,
    Finset.mem_univ _⟩ tt + 1))
  intro t ht
  have ht0 : t0 ≤ t := le_trans (le_max_left _ _) ht
  have hP : 0 < ∑ k, Γ k * (t - tt k) ^ (-d k) := by
    have hk : ∀ k, tt k < t := fun k ↦ by
      have := Finset.le_sup' tt (Finset.mem_univ k)
      linarith [le_max_right t0 (Finset.univ.sup' ⟨k0, Finset.mem_univ _⟩ tt + 1)]
    exact Finset.sum_pos (fun k _ ↦ mul_pos (hΓ k) (Real.rpow_pos_of_pos (sub_pos.2 (hk k)) _))
      ⟨k0, Finset.mem_univ _⟩
  exact Real.log_injOn_pos (hpos t ht0) hP (h t ht0)

end
end MindFormal
