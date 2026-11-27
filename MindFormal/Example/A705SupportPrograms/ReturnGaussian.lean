import MindFormal.Example.A705SupportPrograms.ReturnAdjoint
import MindFormal.Tools.A705SupportPrograms.Riemann
import MindFormal.Tools.DeterministicBrownianShift.ContinuousPath
import MindFormal.Run.ResponsivePerturbation.GaussianProjection

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The projected linear response to the original ground paths is the completed
deterministic Wiener integral of the adjoint kernel, so it is centered Gaussian;
its variance is strictly positive because the `j`-activity innovation enters the
score with derivative one on a terminal interval. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory ProbabilityTheory Metric ResponsiveSearch Filter Topology
open scoped NNReal BigOperators InnerProductSpace
open DeterministicBrownianShift.Joint MathFin.WienerIntegralL2
attribute [local instance] Classical.propDecidable EquationGround.probability

/-- The pre-action window as a horizon. -/
def Hs : ℝ≥0 := ⟨C.tstar, C.ht0.le⟩

theorem Hs_coe : (Hs : ℝ) = C.tstar := rfl

/-- The window's time-L² space. -/
abbrev L2w := Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (Hs : ℝ)))

/-- A time clamped into the window. -/
def cl (s : ℝ) : ℝ≥0 := min s.toNNReal Hs

theorem cl_le (s : ℝ) : cl s ≤ Hs := min_le_right _ _

theorem cl_coe (s : ℝ) : (cl s : ℝ) = min (max s 0) C.tstar := by
  simp [cl, Hs_coe, Real.coe_toNNReal']

theorem cl_eq (s : ℝ) (hs : s ∈ Icc 0 C.tstar) : cl s = s.toNNReal := by
  apply min_eq_left
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs.1]
  exact hs.2

theorem cl_continuous : Continuous fun s ↦ (cl s : ℝ) := by
  simp_rw [cl_coe]; fun_prop

theorem cl_lip (s t : ℝ) : |(cl s : ℝ) - cl t| ≤ |s - t| := by
  rw [cl_coe, cl_coe]
  calc _ ≤ max |max s 0 - max t 0| |C.tstar - C.tstar| := abs_min_sub_min_le_max _ _ _ _
    _ ≤ |s - t| := by
        rw [sub_self, abs_zero]
        exact max_le (abs_max_sub_max_le_abs _ _ _) (abs_nonneg _)

/-- The initial-interval indicator of `(0, s]` on the window. -/
def ind0 (s : ℝ) : L2w := stepIndicatorLp Hs ⟨(0, cl s), bot_le, cl_le s⟩

/-- The terminal-interval indicator of `(t0, t*]`. -/
def tailI (t0 : ℝ≥0) (ht0 : t0 ≤ Hs) : L2w := stepIndicatorLp Hs ⟨(t0, Hs), ht0, le_rfl⟩

theorem vol_Ioc (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ C.tstar) :
    (volume.restrict (Ioc (0 : ℝ) (Hs : ℝ))).real (Ioc a b) = max (b - a) 0 := by
  have hs : Ioc a b ∩ Ioc 0 (Hs : ℝ) = Ioc a b := by
    rw [Ioc_inter_Ioc, max_eq_left ha, min_eq_left (by rw [Hs_coe]; exact hb)]
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, hs, Real.volume_Ioc,
    ENNReal.toReal_ofReal']

theorem inner_ind0 (s t : ℝ) : ⟪ind0 s, ind0 t⟫_ℝ = min (cl s : ℝ) (cl t) := by
  unfold ind0 stepIndicatorLp
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  simp only [StepIndex.interval, StepIndex.lo, StepIndex.hi, NNReal.coe_zero, Ioc_inter_Ioc, max_self]
  rw [vol_Ioc _ _ le_rfl ((min_le_left _ _).trans (by rw [← Hs_coe]; exact_mod_cast cl_le s))]
  rw [sub_zero, max_eq_left (le_min (cl s).coe_nonneg (cl t).coe_nonneg)]
  rfl

theorem inner_tail (t0 : ℝ≥0) (ht0 : t0 ≤ Hs) (s : ℝ) :
    ⟪tailI t0 ht0, ind0 s⟫_ℝ = max ((cl s : ℝ) - t0) 0 := by
  unfold ind0 tailI stepIndicatorLp
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  simp only [StepIndex.interval, StepIndex.lo, StepIndex.hi, NNReal.coe_zero, Ioc_inter_Ioc]
  have h1 : (t0 : ℝ) ⊔ 0 = t0 := max_eq_left t0.coe_nonneg
  have h2 : (Hs : ℝ) ⊓ (cl s : ℝ) = cl s := min_eq_right (by exact_mod_cast cl_le s)
  rw [h1, h2, vol_Ioc _ _ t0.coe_nonneg (by rw [← Hs_coe]; exact_mod_cast cl_le s)]
  rfl

theorem ind0_dist (s t : ℝ) : ‖ind0 s - ind0 t‖ ≤ Real.sqrt |s - t| := by
  have hsq : ‖ind0 s - ind0 t‖ ^ 2 = |(cl s : ℝ) - cl t| := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_ind0, inner_ind0, inner_ind0, min_self, min_self]
    rcases le_total (cl s : ℝ) (cl t) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  exact Real.sqrt_le_sqrt (cl_lip s t)

theorem ind0_continuous : Continuous ind0 := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ind0_dist s t)
  have h : Continuous fun s : ℝ ↦ Real.sqrt |s - t| := by fun_prop
  simpa using h.tendsto t

/-- The adjoint kernel on the loaded rows. -/
def gk (s : ℝ) : Coord → L2w := fun k ↦ (noisy k * qk s k) • ind0 s

/-- The terminal score part. -/
def f0 : Coord → L2w := fun k ↦ (noisy k * sv k) • ind0 C.tstar

/-- The full deterministic integrand. -/
def fK : Coord → L2w := f0 + ∫ s in (0 : ℝ)..C.tstar, gk s

/-- Its Riemann approximations. -/
def Fn (n : ℕ) : Coord → L2w := f0 + riemannSum gk C.tstar n

theorem gk_continuous : Continuous gk :=
  continuous_pi fun k ↦ (continuous_const.mul ((continuous_apply k).comp qk_continuous)).smul ind0_continuous

theorem Fn_tendsto : Tendsto Fn atTop (𝓝 fK) :=
  (riemann_tendsto C.ht0.le gk_continuous.continuousOn).const_add f0

variable {Ω : Type*} [MeasurableSpace Ω] (G : EquationGround Ω Coord)

/-- The original ground as a Brownian filtration. -/
theorem groundB : BrownianFiltration G.μ G.filtration G.brownian :=
  ⟨G.isBrownian, G.adapted, G.joint_independent, G.future_independent⟩

/-- The projected linear response at the reference crossing. -/
def Zres (ω : Ω) : ℝ := scoreL (linSol (wpath G ω) C.tstar)

theorem lin_comb (a : Coord → ℝ) (t : ℝ) :
    (linearIntegral (groundB G) Hs (fun k ↦ a k • ind0 t) : Ω → ℝ) =ᵐ[G.μ]
      fun ω ↦ ∑ k, a k * G.brownian k (cl t) ω := by
  have he : (fun k ↦ a k • ind0 t) = ∑ k, a k • endpointIntegrand Hs k ⟨cl t, cl_le t⟩ := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun b _ hb ↦ by simp [endpointIntegrand, Ne.symm hb]) (by simp)]
    simp [endpointIntegrand, ind0]
  rw [he, map_sum]
  simp_rw [map_smul]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun k ↦ a k • linearIntegral (groundB G) Hs
      (endpointIntegrand Hs k ⟨cl t, cl_le t⟩)),
    ae_all_iff.mpr fun k ↦ Lp.coeFn_smul (a k) (linearIntegral (groundB G) Hs
      (endpointIntegrand Hs k ⟨cl t, cl_le t⟩)),
    ae_all_iff.mpr fun k ↦ linearIntegral_endpoint (groundB G) Hs k ⟨cl t, cl_le t⟩] with ω h1 h2 h3
  rw [h1, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [h2 k, Pi.smul_apply, h3 k, smul_eq_mul]

theorem wpath_eq (ω : Ω) (s : ℝ) (hs : s ∈ Icc 0 C.tstar) (k : Coord) :
    wpath G ω s k = noisy k * G.brownian k (cl s) ω := by
  have h1 : s ≤ 1 := hs.2.trans (tstar_lt.le.trans (by norm_num))
  unfold wpath groundPath
  rw [min_eq_left h1, max_eq_right hs.1, cl_eq s hs]

/-- The Riemann sums of the adjoint representation along one realization. -/
def Rn (ω : Ω) (n : ℕ) : ℝ :=
  pair sv (wpath G ω C.tstar) + riemannSum (fun s ↦ pair (qk s) (wpath G ω s)) C.tstar n

theorem grid_mem (n k : ℕ) (hk : k < n) : ((k : ℝ) + 1) * C.tstar / n ∈ Icc 0 C.tstar := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  refine ⟨by have := C.ht0; positivity, ?_⟩
  rw [div_le_iff₀ hn]
  nlinarith [C.ht0]

theorem Fn_ae (n : ℕ) :
    (linearIntegral (groundB G) Hs (Fn n) : Ω → ℝ) =ᵐ[G.μ] fun ω ↦ Rn G ω n := by
  let LI := linearIntegral (groundB G) Hs
  let sj : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1) * C.tstar / n
  have hF : LI (Fn n) = LI f0 + ∑ j ∈ Finset.range n, (C.tstar / n) • LI (gk (sj j)) := by
    simp only [Fn, riemannSum, map_add, map_sum, map_smul, LI, sj]
  rw [hF]
  filter_upwards [Lp.coeFn_add (LI f0) (∑ j ∈ Finset.range n, (C.tstar / n) • LI (gk (sj j))),
    Lp.coeFn_finsetSum (Finset.range n) (fun j ↦ (C.tstar / n) • LI (gk (sj j))),
    ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (C.tstar / n) (LI (gk (sj j))),
    lin_comb G (fun k ↦ noisy k * sv k) C.tstar,
    ae_all_iff.mpr fun j ↦ lin_comb G (fun k ↦ noisy k * qk (sj j) k) (sj j)] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Finset.sum_apply]
  simp only [Rn, riemannSum]
  congr 1
  · change (LI (fun k ↦ (noisy k * sv k) • ind0 C.tstar)) ω = _
    rw [h4]
    simp only [pair]
    apply Finset.sum_congr rfl; intro k _
    rw [wpath_eq G ω C.tstar ⟨C.ht0.le, le_rfl⟩]; ring
  · apply Finset.sum_congr rfl
    intro j hj
    have hjI := grid_mem n j (Finset.mem_range.mp hj)
    rw [h3 j, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    change C.tstar / n * (LI (fun k ↦ (noisy k * qk (sj j) k) • ind0 (sj j))) ω = _
    rw [h5 j]
    simp only [pair, sj]
    congr 1
    apply Finset.sum_congr rfl; intro k _
    rw [wpath_eq G ω _ hjI]; ring

/-- One full-measure event: continuous, zero-start ground paths. -/
theorem paths_good : ∀ᵐ ω ∂G.μ, ∀ k, Continuous (fun t ↦ G.brownian k t ω) ∧ G.brownian k 0 ω = 0 :=
  ae_all_iff.mpr fun k ↦ (G.isBrownian k).cont.and (G.isBrownian k).eval_zero_ae_eq_zero

theorem wpath_continuous {ω : Ω} (hω : ∀ k, Continuous (fun t ↦ G.brownian k t ω)) :
    Continuous (wpath G ω) :=
  continuous_pi fun k ↦ continuous_const.mul ((hω k).comp (continuous_real_toNNReal.comp
    (continuous_const.max (continuous_id.min continuous_const))))

theorem wpath_zero {ω : Ω} (hω : ∀ k, G.brownian k 0 ω = 0) : wpath G ω 0 = 0 := by
  funext k
  simp [wpath, groundPath, hω k]

/-- The projected response is almost surely the completed Wiener integral of the kernel. -/
theorem Z_ae : Zres G =ᵐ[G.μ] (linearIntegral (groundB G) Hs fK : Ω → ℝ) := by
  have hconv : Tendsto (fun n ↦ linearIntegral (groundB G) Hs (Fn n)) atTop
      (𝓝 (linearIntegral (groundB G) Hs fK)) :=
    ((linearIntegral (groundB G) Hs).continuous.tendsto _).comp Fn_tendsto
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr fun n ↦ Fn_ae G n, paths_good G] with ω h1 h2 h3
  have hwc := wpath_continuous G fun k ↦ (h3 k).1
  have hw0 := wpath_zero G fun k ↦ (h3 k).2
  have hR : Tendsto (Rn G ω) atTop (𝓝 (Zres G ω)) := by
    rw [Zres, represent _ hwc hw0]
    exact (riemann_tendsto C.ht0.le (continuous_finsetSum _ fun c _ ↦
      ((continuous_apply c).comp qk_continuous).mul ((continuous_apply c).comp hwc)).continuousOn).const_add _
  have h1' : Tendsto (fun i ↦ Rn G ω (ns i)) atTop (𝓝 (linearIntegral (groundB G) Hs fK ω)) :=
    h1.congr fun i ↦ h2 (ns i)
  exact tendsto_nhds_unique (hR.comp hns.tendsto_atTop) h1'

/-- The `j`-activity coordinate. -/
abbrev xj : Coord := .inr (.inl 1)

theorem sv_xj : sv xj = 1 := by
  simp [sv, scoreL_apply, mindActivity, mindValue]

theorem fK_xj_ne : fK xj ≠ 0 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C.tstar)).exists_bound_of_continuousOn
    (((continuous_apply xj).comp qk_continuous).continuousOn)
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set η := min C.tstar (1 / (2 * M'))
  have hη : 0 < η := lt_min C.ht0 (by positivity)
  have hηt : η ≤ C.tstar := min_le_left _ _
  have hηM : M' * η ≤ 1 / 2 := by
    have := min_le_right C.tstar (1 / (2 * M'))
    calc M' * η ≤ M' * (1 / (2 * M')) := mul_le_mul_of_nonneg_left this hM'.le
      _ = 1 / 2 := by field_simp
  let t0 : ℝ≥0 := ⟨C.tstar - η, by linarith⟩
  have ht0 : t0 ≤ Hs := by rw [← NNReal.coe_le_coe]; change C.tstar - η ≤ C.tstar; linarith
  let Lx : (Coord → L2w) →L[ℝ] ℝ := (innerSL ℝ (tailI t0 ht0)).comp (ContinuousLinearMap.proj xj)
  have hint : IntervalIntegrable gk volume 0 C.tstar := gk_continuous.intervalIntegrable _ _
  have hval : Lx fK = η + ∫ s in (0 : ℝ)..C.tstar, qk s xj * max ((cl s : ℝ) - t0) 0 := by
    simp only [fK, map_add]
    rw [← Lx.intervalIntegral_comp_comm hint]
    congr 1
    · simp only [Lx, f0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
        inner_smul_right, inner_tail, sv_xj]
      have : (cl C.tstar : ℝ) = C.tstar := by rw [cl_coe, max_eq_left C.ht0.le, min_self]
      rw [this]
      change 1 * 1 * max (C.tstar - (C.tstar - η)) 0 = η
      rw [max_eq_left (by linarith)]; ring
    · apply intervalIntegral.integral_congr
      intro s _
      simp only [Lx, gk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
        inner_smul_right, inner_tail]
      change 1 * qk s xj * _ = _
      ring
  have hcI : Continuous fun s ↦ qk s xj * max ((cl s : ℝ) - t0) 0 :=
    ((continuous_apply xj).comp qk_continuous).mul ((cl_continuous.sub continuous_const).max continuous_const)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcI.intervalIntegrable (μ := volume) 0 (t0 : ℝ)) (hcI.intervalIntegrable (μ := volume) (t0 : ℝ) C.tstar)
  have hfirst : (∫ s in (0 : ℝ)..(t0 : ℝ), qk s xj * max ((cl s : ℝ) - t0) 0) = 0 := by
    have hz : EqOn (fun s ↦ qk s xj * max ((cl s : ℝ) - t0) 0) (fun _ ↦ (0 : ℝ)) (uIcc 0 (t0 : ℝ)) := by
      intro s hs
      rw [uIcc_of_le t0.coe_nonneg] at hs
      have : (cl s : ℝ) ≤ t0 := by
        rw [cl_coe, max_eq_left hs.1]; exact (min_le_left _ _).trans hs.2
      simp [max_eq_right (sub_nonpos.mpr this)]
    rw [intervalIntegral.integral_congr hz]
    simp
  have hsecond : |∫ s in (t0 : ℝ)..C.tstar, qk s xj * max ((cl s : ℝ) - t0) 0| ≤ M' * η * η := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t0 : ℝ)) (b := C.tstar)
      (C := M' * η) (f := fun s ↦ qk s xj * max ((cl s : ℝ) - t0) 0) (fun s hs ↦ by
        rw [uIoc_of_le (by change C.tstar - η ≤ C.tstar; linarith)] at hs
        have hsI : s ∈ Icc 0 C.tstar := ⟨(t0.coe_nonneg).trans hs.1.le, hs.2⟩
        have hq : ‖qk s xj‖ ≤ M' := (hM s hsI).trans (le_max_left _ _)
        have hc : (cl s : ℝ) = s := by rw [cl_coe, max_eq_left hsI.1, min_eq_left hsI.2]
        rw [norm_mul, hc]
        have hm : ‖max (s - (t0 : ℝ)) 0‖ ≤ η := by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          apply max_le _ hη.le
          change s - (C.tstar - η) ≤ η; linarith [hs.2]
        exact mul_le_mul hq hm (norm_nonneg _) hM'.le)
    rw [← Real.norm_eq_abs]
    refine hb.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by change 0 ≤ C.tstar - (C.tstar - η); linarith)]
    change M' * η * (C.tstar - (C.tstar - η)) = M' * η * η
    ring
  have hpos : 0 < Lx fK := by
    rw [hval, ← hsplit, hfirst, zero_add]
    have := (abs_le.mp hsecond).1
    nlinarith
  intro h0
  have : Lx fK = 0 := by
    simp only [Lx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h0, map_zero]
  linarith

/-- The projected response has a nondegenerate centered Gaussian law. -/
theorem Z_law : ∃ v : ℝ≥0, v ≠ 0 ∧ HasLaw (Zres G) (gaussianReal 0 v) G.μ := by
  have hp : 0 < ∑ k, ‖fK k‖ ^ 2 :=
    (sq_pos_of_pos (norm_pos_iff.mpr fK_xj_ne)).trans_le
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖fK k‖) (Finset.mem_univ xj))
  refine ⟨energy Hs fK, ne_of_gt (Real.toNNReal_pos.mpr hp), ?_⟩
  have h := integral_hasLaw (groundB G) Hs fK
  rw [← linearIntegral_eq] at h
  exact h.congr (Z_ae G)

end
end MindFormal.A705SupportPrograms.Return
