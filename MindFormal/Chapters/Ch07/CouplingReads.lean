import MindFormal.Chapters.Ch07.RateSpectra
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
12.29 paragraph 6: when RC8's noise-free reads survive with every part moving. The held-target probe
profile solves I exactly when the complete target is held almost everywhere; a row parallel to a
constant presence column runs on the clock ∫M[βx_i+(1−β)𝓛]; a trace keeps its unforced exponential
sum exactly when its content is inactive almost everywhere; and the spectral averages hold with the
clock in place of the delay. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Real
open scoped NNReal BigOperators Topology

/-- 12.29 (paragraph 6): an integrable g whose integral from 0 vanishes at every t ∈ [0,H] is zero
almost everywhere on (0,H) (Lebesgue differentiation). -/
theorem ae_zero_of_integral_zero {g : ℝ → ℝ} {H : ℝ} (hg : IntervalIntegrable g volume 0 H)
    (h0 : ∀ t ∈ Icc 0 H, ∫ w in (0:ℝ)..t, g w = 0) : ∀ᵐ w, w ∈ Ioo 0 H → g w = 0 := by
  filter_upwards [hg.ae_hasDerivAt_integral] with w hw hwI
  have hH : 0 ≤ H := (hwI.1.trans hwI.2).le
  have hd := hw (by rw [uIcc_of_le hH]; exact Ioo_subset_Icc_self hwI) 0
    (by rw [uIcc_of_le hH]; exact ⟨le_rfl, hH⟩)
  have hloc : (fun x ↦ ∫ t in (0:ℝ)..x, g t) =ᶠ[𝓝 w] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hwI.1 hwI.2] with x hx
    exact h0 x (Ioo_subset_Icc_self hx)
  exact hd.unique ((hasDerivAt_const w (0:ℝ)).congr_of_eventuallyEq hloc)

/-- 12.29 (paragraph 6): RC8's held-target probe profile x(t)=𝒯*+(x*−𝒯*)e^{−νt} solves I's
integral equation with the complete target 𝒯 on [0,H] exactly when 𝒯=𝒯* almost everywhere on
(0,H). -/
theorem held_target_read_iff {ν T0 x0 H : ℝ} (hν : ν ≠ 0) (hH : 0 ≤ H) (T : ℝ → ℝ)
    (hT : IntervalIntegrable T volume 0 H) :
    (∀ t ∈ Icc 0 H, referenceActivity ν T0 x0 t =
      x0 + ∫ w in (0:ℝ)..t, ν * (T w - referenceActivity ν T0 x0 w)) ↔
    ∀ᵐ w, w ∈ Ioo 0 H → T w = T0 := by
  set x := referenceActivity ν T0 x0
  have hxc : Continuous x :=
    continuous_iff_continuousAt.2 fun t ↦ (referenceActivity_solves ν T0 x0 t).continuousAt
  have hBc : Continuous fun w ↦ ν * (T0 - x w) := continuous_const.mul (continuous_const.sub hxc)
  have hftc : ∀ t, ∫ w in (0:ℝ)..t, ν * (T0 - x w) = x t - x0 := by
    intro t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun w _ ↦ referenceActivity_solves ν T0 x0 w) (hBc.intervalIntegrable _ _)]
    simp only [x, referenceActivity_zero]
  have hint : ∀ t ∈ Icc 0 H, IntervalIntegrable (fun w ↦ ν * (T w - x w)) volume 0 t :=
    fun t ht ↦ ((hT.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl ht.2)).sub
      (hxc.intervalIntegrable _ _)).const_mul ν
  constructor
  · intro h
    have hg : IntervalIntegrable (fun w ↦ T w - T0) volume 0 H := hT.sub intervalIntegrable_const
    have h0 : ∀ t ∈ Icc 0 H, ∫ w in (0:ℝ)..t, (T w - T0) = 0 := by
      intro t ht
      have e : ∀ w, ν * (T w - T0) = ν * (T w - x w) - ν * (T0 - x w) := fun w ↦ by ring
      have h4 : ∫ w in (0:ℝ)..t, ν * (T w - T0) = 0 := by
        simp_rw [e]
        rw [intervalIntegral.integral_sub (hint t ht) (hBc.intervalIntegrable _ _), hftc]
        linarith [h t ht]
      rw [intervalIntegral.integral_const_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_left hν
    filter_upwards [ae_zero_of_integral_zero hg h0] with w hw hwI
    linarith [hw hwI]
  · intro h t ht
    have hcong : ∫ w in (0:ℝ)..t, ν * (T w - x w) = ∫ w in (0:ℝ)..t, ν * (T0 - x w) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [h, (Set.countable_singleton t).ae_notMem volume] with w hw hwt hwI
      rw [uIoc_of_le ht.1] at hwI
      have : w ∈ Ioo 0 H := ⟨hwI.1, lt_of_le_of_ne (hwI.2.trans ht.2) (by
        rintro rfl
        exact hwt (by simp [le_antisymm hwI.2 ht.2]))⟩
      rw [hw this]
    rw [hcong, hftc]; ring

/-- 12.29 (RC9.11): a scalar coordinate with ż=κ(z∞−z), κ integrable, runs on the clock
𝒬(t)=∫_0^tκ: z(t)=z∞+(z(0)−z∞)e^{−𝒬(t)}. -/
theorem clock_solution {t zinf : ℝ} (ht : 0 ≤ t) (κ z : ℝ → ℝ)
    (hκ : IntervalIntegrable κ volume 0 t) (hz : ContinuousOn z (Icc 0 t))
    (heq : ∀ s ∈ Icc 0 t, z s = z 0 + ∫ w in (0:ℝ)..s, κ w * (zinf - z w)) :
    z t = zinf + (z 0 - zinf) * exp (-∫ w in (0:ℝ)..t, κ w) := by
  have h := segment_linear ht z κ (fun w ↦ κ w * zinf) hz hκ (hκ.mul_const _) (by
    intro s hs
    rw [heq s hs]
    congr 1
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    ring)
  rw [h]
  have hprim := exp_primitive_integral ht κ hκ
  have : ∫ s in (0:ℝ)..t, exp (∫ w in (0:ℝ)..s, κ w) * (κ s * zinf) =
      zinf * (exp (∫ w in (0:ℝ)..t, κ w) - 1) := by
    rw [← hprim, ← intervalIntegral.integral_const_mul]
    congr 1; funext s; ring
  rw [this]
  have hexp : exp (-∫ w in (0:ℝ)..t, κ w) * exp (∫ w in (0:ℝ)..t, κ w) = 1 := by
    rw [← exp_add]; simp
  linear_combination zinf * hexp

/-- 12.29 (RC9.11), the converse: if the clock-driven row is also the exponential with the same
asymptote and a rate Ω, z(0)≠z∞, then the clock is Ωt, so κ=Ω almost everywhere. -/
theorem clock_forced {H Ω z0 zinf : ℝ} (hH : 0 ≤ H) (hz0 : z0 ≠ zinf) (κ : ℝ → ℝ)
    (hκ : IntervalIntegrable κ volume 0 H)
    (h : ∀ t ∈ Icc 0 H, zinf + (z0 - zinf) * exp (-∫ w in (0:ℝ)..t, κ w) =
      zinf + (z0 - zinf) * exp (-Ω * t)) :
    ∀ᵐ w, w ∈ Ioo 0 H → κ w = Ω := by
  have h0 : ∀ t ∈ Icc 0 H, ∫ w in (0:ℝ)..t, (κ w - Ω) = 0 := by
    intro t ht
    have := h t ht
    have h1 : exp (-∫ w in (0:ℝ)..t, κ w) = exp (-Ω * t) := by
      have hne : z0 - zinf ≠ 0 := sub_ne_zero.2 hz0
      have := mul_left_cancel₀ hne (add_left_cancel this)
      exact this
    have h2 := Real.exp_injective h1
    rw [intervalIntegral.integral_sub (hκ.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl ht.2))
      intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    linarith
  filter_upwards [ae_zero_of_integral_zero (hκ.sub intervalIntegrable_const) h0] with w hw hwI
  linarith [hw hwI]

/-- 12.29 (RC9.12): a trace solving D4 along an activity x, ṙ=λ(x−r), is
r(d)=r(0)e^{−λd}+λ∫_0^de^{−λ(d−w)}x(w)dw. -/
theorem trace_retention {d lam : ℝ} (hd : 0 ≤ d) (x r : ℝ → ℝ)
    (hx : IntervalIntegrable x volume 0 d) (hr : ContinuousOn r (Icc 0 d))
    (heq : ∀ s ∈ Icc 0 d, r s = r 0 + ∫ w in (0:ℝ)..s, lam * (x w - r w)) :
    r d = r 0 * exp (-lam * d) + lam * ∫ w in (0:ℝ)..d, exp (-lam * (d - w)) * x w := by
  have h := segment_linear hd r (fun _ ↦ lam) (fun w ↦ lam * x w) hr intervalIntegrable_const
    (hx.const_mul _) (by
      intro s hs
      rw [heq s hs]
      congr 1
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      ring)
  rw [h]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  · rw [show -(d * lam) = -lam * d by ring]; ring
  · refine intervalIntegral.integral_congr fun w _ ↦ ?_
    rw [show -lam * (d - w) = -(d * lam) + w * lam by ring, exp_add]
    ring

/-- 12.29 (RC9.12): for nonnegative activity and a positive linear residue read (weights γ_l ≥ 0,
one positive), the read keeps its unforced exponential sum at d exactly when the activity is zero
almost everywhere on (0,d). -/
theorem retention_unforced_iff {Λ : Type*} [Fintype Λ] {d : ℝ} (hd : 0 ≤ d) (rate γ r0 : Λ → ℝ)
    (x : ℝ → ℝ) (hx : IntervalIntegrable x volume 0 d) (hx0 : ∀ w, 0 ≤ x w)
    (hrate : ∀ l, 0 < rate l) (hγ : ∀ l, 0 ≤ γ l) {l0 : Λ} (hl0 : 0 < γ l0) :
    (∑ l, γ l * (r0 l * exp (-rate l * d) +
        rate l * ∫ w in (0:ℝ)..d, exp (-rate l * (d - w)) * x w) =
      ∑ l, γ l * (r0 l * exp (-rate l * d))) ↔
    ∀ᵐ w, w ∈ Ioc 0 d → x w = 0 := by
  have hint : ∀ l, IntervalIntegrable (fun w ↦ exp (-rate l * (d - w)) * x w) volume 0 d :=
    fun l ↦ hx.continuousOn_mul (by fun_prop)
  have hnn : ∀ l, 0 ≤ ∫ w in (0:ℝ)..d, exp (-rate l * (d - w)) * x w := fun l ↦
    intervalIntegral.integral_nonneg hd fun w _ ↦ mul_nonneg (exp_pos _).le (hx0 w)
  have hsplit : ∀ l, γ l * (r0 l * exp (-rate l * d) +
      rate l * ∫ w in (0:ℝ)..d, exp (-rate l * (d - w)) * x w) =
      γ l * (r0 l * exp (-rate l * d)) +
        γ l * rate l * ∫ w in (0:ℝ)..d, exp (-rate l * (d - w)) * x w := fun l ↦ by ring
  rw [Finset.sum_congr rfl (fun l _ ↦ hsplit l), Finset.sum_add_distrib, add_eq_left]
  constructor
  · intro h
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦
      mul_nonneg (mul_nonneg (hγ l) (hrate l).le) (hnn l))).1 h l0 (Finset.mem_univ _)
    have hI : ∫ w in (0:ℝ)..d, exp (-rate l0 * (d - w)) * x w = 0 :=
      (mul_eq_zero.1 hterm).resolve_left (mul_pos hl0 (hrate l0)).ne'
    rw [intervalIntegral.integral_of_le hd] at hI
    have := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun w ↦
      mul_nonneg (exp_pos _).le (hx0 w)) ((hint l0).1)).1 hI
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at this
    filter_upwards [this] with w hw hwI
    have := hw hwI
    simp only [Pi.zero_apply, mul_eq_zero, (exp_pos _).ne', false_or] at this
    exact this
  · intro h
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have : ∫ w in (0:ℝ)..d, exp (-rate l * (d - w)) * x w = 0 := by
      rw [intervalIntegral.integral_of_le hd]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [h] with w hw hwI
      rw [hw hwI, mul_zero]
    rw [this, mul_zero]

/-- 12.29 (RC9.11): a receiver row parallel to its presence column, W_i=z𝒞, has II drift
𝒞_j·M(|δ|){(1−β)e_i+βx_i−[βx_i+(1−β)𝓛]z}: the full II keeps it parallel, its coordinate z moving
by ż=M{(1−β)e_i+βx_i−[βx_i+(1−β)𝓛]z} while activities, values, drive and gain move. -/
theorem parallel_row_drift {N n : ℕ} {T Λ : Type*} [Fintype Λ] (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) (z : ℝ)
    (hpar : ∀ l, mindRelation s i l = z * d.presence (mindTrace s l)) (j : Fin N) :
    assembledDrift d u q s (.inl (i, j)) = d.presence (mindTrace s j) * (currentGain d u s *
      ((1 - d.β) * d.drive (u i) (q i) (mindValue s i) + d.β * mindActivity s i -
        (d.β * mindActivity s i + (1 - d.β) * presenceLoad d s) * z)) := by
  rw [relation_drift_eq]
  have hsum : ∑ l, mindRelation s i l * mindActivity s l = z * presenceLoad d s := by
    simp only [hpar, presenceLoad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [structuralBracket, hsum, hpar j]
  ring

end
end MindFormal
