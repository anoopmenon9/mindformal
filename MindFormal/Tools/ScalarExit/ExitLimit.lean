import MindFormal.Tools.ScalarExit.FiniteExit
import MindFormal.Tools.ScalarExit.StoppedMean
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.ScalarExit
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- A scale ratio stays between its boundary values on the absorbing interval. -/
theorem probability_bounds (K d : ℝ) {a b z : ℝ} (hab : a < b) (hz : z ∈ Icc a b) :
    0 ≤ probability K d a b z ∧ probability K d a b z ≤ 1 := by
  have h₁ : 0 ≤ scale K d a z := intervalIntegral.integral_nonneg hz.1 (fun _ _ ↦ (density_pos K d _).le)
  have h₂ : 0 ≤ scale K d z b := intervalIntegral.integral_nonneg hz.2 (fun _ _ ↦ (density_pos K d _).le)
  have he : scale K d a z+scale K d z b = scale K d a b :=
    intervalIntegral.integral_add_adjacent_intervals
      ((density_continuous K d).intervalIntegrable a z) ((density_continuous K d).intervalIntegrable z b)
  exact ⟨div_nonneg h₁ (scale_pos K d hab).le,
    (div_le_one (scale_pos K d hab)).mpr (by linarith)⟩

/-- The source OU integral equation gives the increment equation used in the
finite-block exit argument. -/
theorem ou_increments {Ω J : Type*} (B : J → ℝ≥0 → Ω → ℝ) (j : J)
    (X : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t ↦ X t ω)
    (ν d x₀ σ : ℝ)
    (eqn : ∀ t ω, X t ω = x₀+MathFin.AdaptedDrift.driftPath (fun t ω ↦ ν*(d-X t ω)) t ω+σ*B j t ω)
    (ω : Ω) (s t : ℝ≥0) :
    X t ω-X s ω = (∫ u in (s:ℝ)..(t:ℝ), ν*(d-X u.toNNReal ω))+σ*(B j t ω-B j s ω) := by
  have hf : Continuous (fun u : ℝ ↦ ν*(d-X u.toNNReal ω)) :=
    (continuous_const.sub ((hc ω).comp continuous_real_toNNReal)).const_mul ν
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 s) (hf.intervalIntegrable (μ := volume) s t)
  rw [eqn t ω,eqn s ω]
  simp only [MathFin.AdaptedDrift.driftPath,setIntegral_Ioc_timeMeasure]
  linarith

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- The first finite absorbing boundary is the value of the scale martingale:
the Gaussian block argument proves finite exit, then bounded convergence
removes the finite cap. This is the probability interpretation in OC1.7. -/
theorem ou_exit_probability (hB : BrownianFiltration μ ℱ B) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (hB0 : ∀ ω, B j 0 ω = 0)
    (X : ℝ≥0 → Ω → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    {ν υ d L x₀ : ℝ} (hν : 0 ≤ ν) (hυ : υ ≠ 0) (hL : 0 < L) (hx₀ : |x₀| ≤ L)
    (h0 : ∀ ω, X 0 ω = x₀)
    (eqn : ∀ t ω, X t ω = x₀+MathFin.AdaptedDrift.driftPath (fun t ω ↦ ν*(d-X t ω)) t ω+(2*υ)*B j t ω) :
    μ.real {ω | stoppedValue X (levelHit (fun t ω ↦ |X t ω|) L) ω = L} =
      probability (ν/(4*υ^2)) d (-L) L x₀ := by
  let τ := levelHit (fun t ω ↦ |X t ω|) L
  let R := stoppedValue X τ
  let p := probability (ν/(4*υ^2)) d (-L) L
  let Y := fun (n : ℕ) ω ↦ X (cappedLevelHit (fun t ω ↦ |X t ω|) L n ω) ω
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_levelHit
    (fun t ↦ continuous_abs.comp_stronglyMeasurable (hXa t)) (fun ω ↦ (hXc ω).abs) L
  have hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := finite_exit_ae hB j X hXa hXc hν (mul_ne_zero (by norm_num) hυ)
    (fun ω s t _ ↦ ou_increments B j X hXc ν d x₀ (2*υ) eqn ω s t)
  have hRm : Measurable R := (measurable_stoppedValue (hXa.isStronglyProgressive_of_continuous hXc) hτ).mono hτ.measurableSpace_le le_rfl
  have hYm (n : ℕ) : Measurable (Y n) := by
    have h := (hXa.stoppedProcess hXc hτ n).measurable.mono (ℱ.le n) le_rfl
    change Measurable (fun ω ↦ stoppedProcess X τ n ω) at h
    simpa only [τ,stopped_eq_cap,Y] using h
  have hpc : Continuous p := (probability_smooth _ _ _ _).continuous
  have hb (n : ℕ) (ω) : |p (Y n ω)| ≤ 1 := by
    have h := probability_bounds (ν/(4*υ^2)) d (by linarith : -L < L)
      (abs_le.mp (stopped_abs_bound X hXc (L := L) (fun ω ↦ by rw [h0 ω]; exact hx₀) n ω))
    exact (abs_of_nonneg h.1).trans_le h.2
  have htend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ p (Y n ω)) atTop (𝓝 (p (R ω))) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hω
    have hn : ∀ᶠ n : ℕ in atTop, t ≤ (n:ℝ≥0) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)
    apply tendsto_const_nhds.congr'
    filter_upwards [hn] with n hn
    have he : cappedLevelHit (fun t ω ↦ |X t ω|) L n ω = t := by
      apply WithTop.coe_injective
      rw [coe_cappedLevelHit]
      change min (τ ω) _ = _
      rw [← ht,min_eq_left (WithTop.coe_le_coe.mpr hn)]
    change p (X (τ ω).untopA ω) = p (Y n ω)
    rw [← ht]
    simp only [Y,he]
    rfl
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1:ℝ))
    (fun n ↦ (hpc.measurable.comp (hYm n)).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ .of_forall fun ω ↦ hb n ω) htend
  have hmeans (n : ℕ) : (∫ ω, p (Y n ω) ∂μ) = p x₀ :=
    stopped_scale_mean hB j hBc hB0 X hXa hXc hν hυ hx₀ h0 eqn n
  have hmean : (∫ ω, p (R ω) ∂μ) = p x₀ :=
    tendsto_nhds_unique hlim (by
      have he : (fun n ↦ ∫ ω, (p ∘ Y n) ω ∂μ) = fun _ ↦ p x₀ := funext hmeans
      rw [he]
      exact tendsto_const_nhds)
  have hvalue : (fun ω ↦ p (R ω)) =ᵐ[μ] {ω | R ω = L}.indicator (fun _ ↦ (1:ℝ)) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hω
    have hc := levelHit_contact (X := fun t ω ↦ |X t ω|) (ω := ω) (hXc ω).abs
      (by rw [h0 ω]; exact hx₀) ht.symm
    have hr : R ω = X t ω := by change X (τ ω).untopA ω = _; rw [← ht]; rfl
    rw [← hr] at hc
    by_cases he : R ω = L
    · rw [Set.indicator_of_mem (show ω ∈ {ω | R ω = L} from he),he]
      exact probability_upper _ _ (by linarith)
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | R ω = L} from he)]
      have hn : R ω = -L := (abs_eq (hL.le)).mp hc |>.resolve_left he
      rw [hn]
      exact probability_lower _ _ _ _
  rw [integral_congr_ae hvalue,integral_indicator (measurableSet_eq_fun hRm measurable_const),setIntegral_const] at hmean
  simp only [smul_eq_mul,mul_one] at hmean
  exact hmean

end
end MindFormal.ScalarExit
