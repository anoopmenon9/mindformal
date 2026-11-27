import MindFormal.Tools.ExponentialIntegral
set_option linter.style.header false

/-! A scalar coordinate with a linear restoring drift `−a(v − m)` driven by the
ground's vector integral whose row has constant norm `G` (the row itself may be
random and predictable, correlated with every other row): its mean, its exact
variance at every horizon, and the stationary variance `G²/(2a)`. Variation of
constants pathwise, the library's integration by parts, the isometry and the
martingale cross term. No mind object. -/
namespace MindFormal.A730ValueChoice
noncomputable section
open MeasureTheory ProbabilityTheory Set Real ItoFiltration
open scoped NNReal

/-- Pathwise variation of constants for `u = u₀ − a∫(u − m) + M`, `M(0) = 0`. -/
theorem affine_variation {a m T : ℝ} (hT : 0 ≤ T) {u M : ℝ → ℝ} (hu : Continuous u)
    (hM : Continuous M)
    (heq : ∀ t ∈ Icc 0 T, u t = u 0 + (∫ s in (0 : ℝ)..t, -a * (u s - m)) + M t) :
    u T - m = exp (-a * T) * (u 0 - m) +
      (M T - ∫ x in (0 : ℝ)..T, M x * (a * exp (-a * (T - x)))) := by
  let Y : ℝ → ℝ := fun t ↦ u 0 + ∫ s in (0 : ℝ)..t, -a * (u s - m)
  let Z : ℝ → ℝ := fun t ↦ exp (a * t) * (Y t - m) + ∫ x in (0 : ℝ)..t, a * exp (a * x) * M x
  have hc1 : Continuous fun s ↦ -a * (u s - m) := by fun_prop
  have hc2 : Continuous fun x ↦ a * exp (a * x) * M x := by fun_prop
  have hY : ∀ t, HasDerivAt Y (-a * (u t - m)) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable 0 t)
      (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt).const_add (u 0)
  have hE : ∀ t, HasDerivAt (fun t ↦ exp (a * t)) (exp (a * t) * a) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul a).exp
  have hZ : ∀ t, HasDerivAt Z (exp (a * t) * a * (Y t - m) + exp (a * t) * (-a * (u t - m)) +
      a * exp (a * t) * M t) t := fun t ↦
    ((hE t).mul ((hY t).sub_const m)).add
      (intervalIntegral.integral_hasDerivAt_right (hc2.intervalIntegrable 0 t)
        (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt)
  have hYu : ∀ t ∈ Icc 0 T, Y t = u t - M t := fun t ht ↦ by
    have := heq t ht; simp only [Y]; linarith
  have hconst := constant_of_has_deriv_right_zero (f := Z) (a := 0) (b := T)
    (fun t _ ↦ (hZ t).continuousAt.continuousWithinAt) fun t ht ↦ by
      have h := (hZ t).hasDerivWithinAt (s := Ici t)
      convert h using 1
      rw [hYu t (Ico_subset_Icc_self ht)]
      ring
  have hT' := hconst T ⟨hT, le_rfl⟩
  have hZ0 : Z 0 = u 0 - m := by simp [Z, Y]
  rw [hZ0] at hT'
  simp only [Z] at hT'
  have hYT := hYu T ⟨hT, le_rfl⟩
  have hint : ∫ x in (0 : ℝ)..T, M x * (a * exp (-a * (T - x))) =
      exp (-a * T) * ∫ x in (0 : ℝ)..T, a * exp (a * x) * M x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show -a * (T - x) = -a * T + a * x by ring, exp_add]
    ring
  have hEE : exp (-a * T) * exp (a * T) = 1 := by rw [← exp_add]; simp
  rw [hint]
  have key : u T - m = (Y T - m) + M T := by rw [hYT]; ring
  rw [key]
  have hYm : Y T - m = exp (-a * T) * ((u 0 - m) - ∫ x in (0 : ℝ)..T, a * exp (a * x) * M x) := by
    rw [← hT']
    linear_combination (-(Y T - m)) * hEE
  rw [hYm]
  ring

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype J] [IsProbabilityMeasure μ] {B : J → ℝ≥0 → Ω → ℝ}

/-- The decaying-kernel weighted loadings have exact energy `G²(1 − e^{−2aH})/(2a)`
when the row's squared norm is `G²`. -/
theorem sum_norm_expWeight_sq_eq {a : ℝ} (ha : 0 < a) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ H)) {G : ℝ}
    (hf : ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f j z) ^ 2 = G ^ 2) :
    (∑ j, ‖mulWeightOn H (fun s (_ : Ω) ↦ expWeight a H s)
      (expWeight_predictable a H) (expWeight_bound ha.le H) (f j)‖ ^ 2) =
        G ^ 2 * ((1 - exp (-2 * a * H)) / (2 * a)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let g := fun j ↦ mulWeightOn H (fun s (_ : Ω) ↦ expWeight a H s)
    (expWeight_predictable a H) (expWeight_bound ha.le H) (f j)
  have he (j) : ‖g j‖ ^ 2 = ∫ z, (g j z) ^ 2 ∂predMeasure ℱ μ H := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have ht : Integrable (fun s : ℝ ↦ expWeight a H s ^ 2) (volume.restrict (Ioc (0 : ℝ) H)) :=
    ((by unfold expWeight; fun_prop :
      Continuous (fun s : ℝ ↦ expWeight a H s ^ 2)).intervalIntegrable (μ := volume) 0 H).1
  have hp := time_projection_preserving (μ := μ) (ℱ := ℱ) H
  calc
    _ = ∫ z, ∑ j, (g j z) ^ 2 ∂predMeasure ℱ μ H := by
      change (∑ j, ‖g j‖ ^ 2) = _
      rw [integral_finsetSum _ (fun j _ ↦ (Lp.memLp (g j)).integrable_sq)]
      exact Finset.sum_congr rfl (fun j _ ↦ he j)
    _ = ∫ z, G ^ 2 * expWeight a H z.1 ^ 2 ∂predMeasure ℱ μ H := by
      refine integral_congr_ae ?_
      filter_upwards [hf, ae_all_iff.mpr fun j ↦
        coeFn_mulWeightOn H (fun s (_ : Ω) ↦ expWeight a H s)
          (expWeight_predictable a H) (expWeight_bound ha.le H) (f j)] with z hz heq
      simp_rw [show ∀ j, g j z = expWeight a H z.1 * f j z from heq, mul_pow,
        ← Finset.mul_sum, hz]
      ring
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      calc
        _ = ∫ s, expWeight a H s ^ 2 ∂Measure.map (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ))
            (predMeasure ℱ μ H) :=
          (integral_map hp.measurable.aemeasurable
            (by rw [hp.map_eq]; exact ht.aestronglyMeasurable)).symm
        _ = _ := by rw [hp.map_eq, expWeight_energy ha H]

/-- The weighted integral at the horizon: its square mean is its loadings' energy. -/
theorem itoVecCont_sq_horizon (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (g : J → Lp ℝ 2 (predMeasure ℱ μ H)) :
    MemLp (itoVecCont B H g H) 2 μ ∧ ∫ ω, itoVecCont B H g H ω ^ 2 ∂μ = ∑ k, ‖g k‖ ^ 2 := by
  have hv := (itoVecCont_spec hB H g).2.2.2 H
  rw [min_self] at hv
  have hF : itoVecCont B H g H =ᵐ[μ] ⇑(∑ j, itoAt hB j H H (g j)) := by
    filter_upwards [hv, Lp.coeFn_finsetSum Finset.univ fun j ↦ itoAt hB j H H (g j)] with ω h1 h2
    rw [h1, h2, Finset.sum_apply]
  refine ⟨(Lp.memLp _).ae_eq hF.symm, ?_⟩
  have hs : ∫ ω, itoVecCont B H g H ω ^ 2 ∂μ = ∑ k, ‖cut μ H H (g k)‖ ^ 2 := by
    rw [← itoVecAt_norm_sq hB H H g, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF] with ω h
    rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine hs.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hsupp : ∀ᵐ z ∂predMeasure ℱ μ H, z ∈ cutSet (Ω := Ω) H := by
    rw [predMeasure_eq_restrict]
    exact ae_restrict_mem (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 H MeasurableSet.univ)
  rw [norm_cut_sq, Measure.restrict_eq_self_of_ae_mem hsupp, ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The held affine coordinate. If `v` has continuous paths, an entering value
known at time zero with finite second moment, and satisfies on `[0, H]`
`v(t) = v(0) − ∫₀ᵗ a(v − m) + M(t)`, `M` the ground's vector integral of a
predictable row of squared norm `G²`, then almost surely
`v(H) − m = e^{−aH}(v(0) − m) + ∫₀ᴴ e^{−a(H−s)} dM_s`, the mean relaxes as
`m + e^{−aH}(E v(0) − m)` and the variance is exactly
`e^{−2aH} Var v(0) + (G²/2a)(1 − e^{−2aH})`. -/
theorem held_affine_moments (hB : BrownianFiltration μ ℱ B) {a m G : ℝ} (ha : 0 < a) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (predMeasure ℱ μ H))
    (hf : ∀ᵐ z ∂predMeasure ℱ μ H, ∑ j, (f j z) ^ 2 = G ^ 2)
    (v : ℝ≥0 → Ω → ℝ) (hv0 : StronglyMeasurable[ℱ 0] (v 0)) (hL2 : MemLp (v 0) 2 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t ↦ v t ω)
    (heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ H → v t ω = v 0 ω +
      (∫ s in (0 : ℝ)..t, -a * (v s.toNNReal ω - m)) + itoVecCont B H f t ω) :
    (∀ᵐ ω ∂μ, v H ω - m = exp (-a * H) * (v 0 ω - m) +
      itoVecCont B H (fun j ↦ mulWeightOn H (fun s (_ : Ω) ↦ expWeight a H s)
        (expWeight_predictable a H) (expWeight_bound ha.le H) (f j)) H ω) ∧
    MemLp (v H) 2 μ ∧
    ∫ ω, v H ω ∂μ = m + exp (-a * H) * (∫ ω, v 0 ω ∂μ - m) ∧
    ∫ ω, (v H ω - ∫ ω', v H ω' ∂μ) ^ 2 ∂μ =
      exp (-2 * a * H) * ∫ ω, (v 0 ω - ∫ ω', v 0 ω' ∂μ) ^ 2 ∂μ +
        G ^ 2 / (2 * a) * (1 - exp (-2 * a * H)) := by
  set g := fun j ↦ mulWeightOn H (fun s (_ : Ω) ↦ expWeight a H s)
    (expWeight_predictable a H) (expWeight_bound ha.le H) (f j)
  set I := itoVecCont B H g
  set M := itoVecCont B H f
  -- the representation
  have hparts := itoVecCont_mulWeightOn_parts_of_hasDerivAt hB H (fun s (_ : Ω) ↦ expWeight a H s)
    (fun s (_ : Ω) ↦ a * expWeight a H s) (expWeight_predictable a H) (expWeight_bound ha.le H)
    (Filter.Eventually.of_forall fun _ ↦ (by unfold expWeight; fun_prop : Continuous
      fun t ↦ a * expWeight a H t).continuousOn)
    (Filter.Eventually.of_forall fun _ x _ ↦ expWeight_derivative a H x) f
  have hrep : ∀ᵐ ω ∂μ, v H ω - m = exp (-a * H) * (v 0 ω - m) + I H ω := by
    filter_upwards [hparts, hcont, heq, (itoVecCont_spec hB H f).1] with ω hp hc he hMc
    have hu : Continuous fun t : ℝ ↦ v t.toNNReal ω := hc.comp continuous_real_toNNReal
    have hMc' : Continuous fun t : ℝ ↦ M t.toNNReal ω := hMc.comp continuous_real_toNNReal
    have hvar := affine_variation (a := a) (m := m) H.coe_nonneg hu hMc' fun t ht ↦ by
        have h := he t.toNNReal (by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1]; exact ht.2)
        rw [Real.coe_toNNReal _ ht.1] at h
        simpa using h
    simp only [Real.toNNReal_coe, Real.toNNReal_zero] at hvar
    rw [show I H ω = _ from hp, hvar]
    simp only [M, expWeight, sub_self, mul_zero, exp_zero, one_mul]
  -- moments of the weighted integral
  have hmart : Martingale I ℱ μ := itoVecCont_martingale hB H g
  obtain ⟨hIL2, hI2⟩ := itoVecCont_sq_horizon hB H g
  have hI0 : ∀ ω, I 0 ω = 0 := (itoVecCont_spec hB H g).2.1
  have hce : μ[I H | ℱ 0] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hmart.condExp_ae_eq (show (0 : ℝ≥0) ≤ H from H.2)] with ω h
    rw [h, hI0]
  have hEI : ∫ ω, I H ω ∂μ = 0 := by
    rw [← integral_condExp (ℱ.le 0), MeasureTheory.integral_congr_ae hce,
      MeasureTheory.integral_zero]
  have hint : Integrable (fun ω ↦ v 0 ω * I H ω) μ := hL2.integrable_mul hIL2
  have hcross : ∫ ω, v 0 ω * I H ω ∂μ = 0 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ 0) hv0 hint
      (hIL2.integrable one_le_two)
    rw [← integral_condExp (ℱ.le 0)]
    refine (MeasureTheory.integral_congr_ae ?_).trans (MeasureTheory.integral_zero _ _)
    filter_upwards [hpull, hce] with ω h1 h2
    change μ[v 0 * I H | ℱ 0] ω = 0
    rw [h1, Pi.mul_apply, h2, mul_zero]
  have henergy : ∫ ω, I H ω ^ 2 ∂μ = G ^ 2 * ((1 - exp (-2 * a * H)) / (2 * a)) := by
    rw [hI2]; exact sum_norm_expWeight_sq_eq ha H f hf
  -- assemble
  set c := exp (-a * H)
  have hcc : c ^ 2 = exp (-2 * a * H) := by
    simp only [c]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hv0i : Integrable (v 0) μ := hL2.integrable one_le_two
  have hIi : Integrable (I H) μ := hIL2.integrable one_le_two
  have hvH : v H =ᵐ[μ] fun ω ↦ m + c * (v 0 ω - m) + I H ω := by
    filter_upwards [hrep] with ω h; linarith
  have hmem : MemLp (v H) 2 μ :=
    (((memLp_const m).add ((hL2.sub (memLp_const m)).const_mul c)).add hIL2).ae_eq hvH.symm
  have i0 : Integrable (fun ω ↦ c * (v 0 ω - m)) μ := (hv0i.sub (integrable_const m)).const_mul c
  have i0' : Integrable (fun ω ↦ m + c * (v 0 ω - m)) μ := (integrable_const m).add i0
  have hmean : ∫ ω, v H ω ∂μ = m + c * (∫ ω, v 0 ω ∂μ - m) := by
    rw [MeasureTheory.integral_congr_ae hvH, integral_add i0' hIi, hEI, add_zero,
      integral_add (integrable_const m) i0, MeasureTheory.integral_const_mul,
      integral_sub hv0i (integrable_const m)]
    simp
  refine ⟨hrep, hmem, hmean, ?_⟩
  set E0 := ∫ ω, v 0 ω ∂μ
  have hcen : (fun ω ↦ (v H ω - ∫ ω', v H ω' ∂μ) ^ 2) =ᵐ[μ]
      fun ω ↦ c ^ 2 * (v 0 ω - E0) ^ 2 + 2 * c * (v 0 ω * I H ω) - 2 * c * E0 * I H ω +
        I H ω ^ 2 := by
    filter_upwards [hvH] with ω h
    rw [h, hmean]
    ring
  have i1 : Integrable (fun ω ↦ c ^ 2 * (v 0 ω - E0) ^ 2) μ :=
    ((hL2.sub (memLp_const E0)).integrable_sq).const_mul _
  have i2 : Integrable (fun ω ↦ I H ω ^ 2) μ := hIL2.integrable_sq
  have i3 : Integrable (fun ω ↦ 2 * c * (v 0 ω * I H ω)) μ := hint.const_mul _
  have i4 : Integrable (fun ω ↦ 2 * c * E0 * I H ω) μ := hIi.const_mul _
  have i5 : Integrable (fun ω ↦ c ^ 2 * (v 0 ω - E0) ^ 2 + 2 * c * (v 0 ω * I H ω)) μ := i1.add i3
  have i6 : Integrable (fun ω ↦ c ^ 2 * (v 0 ω - E0) ^ 2 + 2 * c * (v 0 ω * I H ω) -
      2 * c * E0 * I H ω) μ := i5.sub i4
  rw [MeasureTheory.integral_congr_ae hcen, integral_add i6 i2, integral_sub i5 i4,
    integral_add i1 i3, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hcross, hEI, henergy, hcc]
  have h2a : (2 * a) ≠ 0 := by positivity
  field_simp
  ring

end
end MindFormal.A730ValueChoice
