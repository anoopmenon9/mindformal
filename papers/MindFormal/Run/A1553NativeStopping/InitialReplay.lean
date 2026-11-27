/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1553NativeStopping.InitialStability

set_option linter.style.header false

namespace MindFormal.A1553NativeStopping
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
  A914PrimitiveLaw A1067NativeFlowKernel
open scoped NNReal ENNReal Topology

private def roundReal (l : ℕ) (r : ℝ) : ℝ := (⌊r * 2 ^ l⌋ : ℝ) / 2 ^ l

private theorem dist_roundReal (l : ℕ) (r : ℝ) : dist (roundReal l r) r ≤ (2 ^ l)⁻¹ := by
  have hp : (0 : ℝ) < 2 ^ l := by positivity
  have h₁ := Int.floor_le (r * 2 ^ l)
  have h₂ := Int.lt_floor_add_one (r * 2 ^ l)
  have hsub : roundReal l r - r = ((⌊r * 2 ^ l⌋ : ℝ) - r * 2 ^ l) / 2 ^ l := by
    unfold roundReal
    field_simp
  rw [Real.dist_eq, hsub, abs_div, abs_of_pos hp, div_le_iff₀ hp, inv_mul_cancel₀ hp.ne', abs_le]
  constructor <;> linarith

variable {N n p q m k : ℕ}

private def roundParameter (l : ℕ) (a : Par N n p q k) : Par N n p q k :=
  WithLp.toLp 2 fun i ↦ roundReal l (a i)

private theorem measurable_roundParameter (l : ℕ) :
    Measurable (roundParameter (N := N) (n := n) (p := p) (q := q) (k := k) l) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  have hi := (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2
    ((ParIdx N n p q k) → ℝ))
  exact (measurable_from_top.comp (Int.measurable_floor.comp (hi.mul_const _))).div_const _

private theorem countable_roundParameter (l : ℕ) :
    (range (roundParameter (N := N) (n := n) (p := p) (q := q) (k := k) l)).Countable := by
  refine (countable_range (fun u : ParIdx N n p q k → ℤ ↦
    (WithLp.toLp 2 (fun i ↦ (u i : ℝ) / 2 ^ l) : Par N n p q k))).mono ?_
  rintro _ ⟨a, rfl⟩
  exact ⟨fun i ↦ ⌊a i * 2 ^ l⌋, rfl⟩

private theorem norm_roundParameter (l : ℕ) (a : Par N n p q k) :
    ‖roundParameter l a - a‖ ≤ (Fintype.card (ParIdx N n p q k) : ℝ) * (2 ^ l)⁻¹ := by
  rw [← dist_eq_norm]
  let b := roundParameter l a
  calc
    dist b a = dist (mkPar (parS b) (parZ b) (parT b)) (mkPar (parS a) (parZ a) (parT a)) := by
      rw [mkPar_parts, mkPar_parts]
    _ ≤ _ := (dist_mkPar_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (max_le ((dist_pi_le_iff (by positivity)).mpr fun i ↦ dist_roundReal l (a (.inl i)))
        (max_le (dist_roundReal l (a (.inr (.inl ()))))
          ((dist_pi_le_iff (by positivity)).mpr fun j ↦ dist_roundReal l (a (.inr (.inr j))))))
      (by positivity))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous]
  {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ F B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
  (I : EquationInstance N n (Fin p) (Fin q) (Fin m)) (hI : HSInstanceAdmission I)
  (inp : InputFamily N) (H ρ U R : ℝ≥0) (w : Fin k → Fin N)

include hB hnull

set_option maxHeartbeats 1200000 in
-- This also proves convergence in the continuous-path norm for the countable rounded values.
/-- Replay works at a parameter measurable in the actual entering filtration,
without conditioning on any one parameter value of probability zero. -/
theorem initSolution_replayed
    {G : WienerBank m → C(Par N n p q k, C(HorizonTime (H : ℝ), St N n p q))}
    (hG : ∀ a, (fun ω : Canon (driverLaw m) ↦ G (toPrim (driverLaw m) ω).2 a) =ᵐ[
        (driverLaw m).completion]
      pathOn H (flowSol I hI inp H ρ U R (driver_brownian m) (canon_null _) w a)
        (flowSol_spec I hI inp H ρ U R (driver_brownian m) (canon_null _) w a).1)
    {θ : Ω → Par N n p q k} (hθ : Measurable[F 0] θ)
    {W : ℝ≥0 → Ω → St N n p q}
    (hW : (initCoeff I hI inp H ρ U R w hθ).IsSolution (μ := μ) (T := H) B
      (.floor mindFloor) (initStart R θ) W) :
    ∀ᵐ ω ∂μ, pathOn H W hW.1 ω = G (originalDrivers μ B ω) (θ ω) := by
  let θl (l : ℕ) := roundParameter l ∘ θ
  have hm l : Measurable[F 0] (θl l) := (measurable_roundParameter l).comp hθ
  have hC l : (range (θl l)).Countable :=
    (countable_roundParameter l).mono (range_comp_subset_range _ _)
  choose Wl hWl using fun l ↦ exists_initSolution I hI inp H ρ U R w hB hnull (hm l)
  have hver (l : ℕ) : ∀ᵐ ω ∂μ,
      pathOn H (Wl l) (hWl l).1 ω = G (originalDrivers μ B ω) (θl l ω) := by
    have hband := (ae_ball_iff (hC l)).mpr fun a _ ↦
      initSolution_on_parameter I hI inp H ρ U R w hB hnull (hm l) (hWl l) a
    have hfixed := (ae_ball_iff (hC l)).mpr fun a _ ↦
      driverFlow_original hB hnull I hI inp H ρ U R w a (hG a)
    filter_upwards [hband, hfixed] with ω hb hf
    rw [hf _ (mem_range_self ω)]
    apply ContinuousMap.ext
    intro t
    exact hb _ (mem_range_self ω) rfl (t : ℝ).toNNReal
  let C : ℝ≥0∞ := flowDataConst (k := k) I hI inp H U R 0 * flowExp I hI H U R 0
  have hCfin : C ≠ ∞ :=
    ENNReal.mul_ne_top (flowDataConst_ne_top I hI inp H U R 0) ENNReal.ofReal_ne_top
  let K : ℝ := Fintype.card (ParIdx N n p q k)
  let X : ℕ → Ω → ℝ≥0∞ := fun l ω ↦
    edist (pathOn H (Wl l) (hWl l).1 ω) (pathOn H W hW.1 ω) ^ ((2 * 0 + 2 : ℕ) : ℝ)
  have hXm (l : ℕ) : Measurable (X l) :=
    ((measurable_pathOn H (hWl l).1 fun t ↦
      ((hWl l).2.1 t).measurable.mono (F.le t) le_rfl).edist
      (measurable_pathOn H hW.1 fun t ↦ (hW.2.1 t).measurable.mono (F.le t) le_rfl)).pow_const _
  have hXi (l : ℕ) : ∫⁻ ω, X l ω ∂μ ≤ C * K.toNNReal * (2⁻¹ : ℝ≥0∞) ^ l := by
    refine (initSolution_moment I hI inp H ρ U R w hB hnull (hm l) hθ 0 (hWl l) hW).trans ?_
    change C * _ ≤ C * _ * _
    rw [mul_assoc C]
    refine mul_le_mul' le_rfl ?_
    calc
      ∫⁻ ω, ENNReal.ofReal ‖θl l ω - θ ω‖ ^ (0 + 1) ∂μ ≤
          ∫⁻ _ω, ENNReal.ofReal (K * (2 ^ l)⁻¹) ∂μ :=
        lintegral_mono fun ω ↦ by
          rw [pow_one]
          exact ENNReal.ofReal_le_ofReal (norm_roundParameter l (θ ω))
      _ = K.toNNReal * (2⁻¹ : ℝ≥0∞) ^ l := by
        rw [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.inv_pow]
        rfl
  have hsum : ∫⁻ ω, ∑' l, X l ω ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun l ↦ (hXm l).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hXi)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hCfin ENNReal.coe_ne_top) ENNReal.ofNat_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hXm) hsum, ae_all_iff.mpr hver] with ω hω hvω
  have hX0 : Tendsto (fun l ↦ X l ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hE0 : Tendsto (fun l ↦ edist (pathOn H (Wl l) (hWl l).1 ω) (pathOn H W hW.1 ω))
      atTop (𝓝 0) := by
    have hc := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hX0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
    refine hc.congr fun l ↦ ?_
    simp only [Function.comp, X, ← ENNReal.rpow_mul]
    norm_num
  have h₁ := tendsto_iff_edist_tendsto_0.mpr hE0
  have hθl : Tendsto (fun l ↦ θl l ω) atTop (𝓝 (θ ω)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun l ↦ norm_roundParameter l (θ ω)) ?_)
    have h : Tendsto (fun l : ℕ ↦ (2 ^ l : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
        (show (1 : ℝ) < 2 by norm_num))
    simpa only [mul_zero] using h.const_mul K
  exact tendsto_nhds_unique (h₁.congr hvω)
    (((G (originalDrivers μ B ω)).continuous.tendsto _).comp hθl)

end
end MindFormal.A1553NativeStopping
