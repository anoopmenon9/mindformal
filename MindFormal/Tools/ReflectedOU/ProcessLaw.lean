import MindFormal.Tools.ReflectedOU.IntegralIdentification
import MindFormal.Tools.ReflectedOU.Clock
set_option linter.style.header false

namespace MindFormal.ReflectedOU
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace
open ItoFiltration MathFin.WienerIntegralL2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Unit → ℝ≥0 → Ω → ℝ}

omit mΩ in
theorem integralProcess_continuous (ν G : ℝ) {W : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hc : Continuous (fun t ↦ W t ω)) :
    Continuous (fun t ↦ integralProcess ν G W t ω) := by
  have hi : Continuous (fun s : ℝ ↦ ν*Real.exp (ν*s)*(G*(W s.toNNReal ω-W 0 ω))) := by
    exact (by fun_prop : Continuous (fun s : ℝ ↦ ν*Real.exp (ν*s))).mul
      (continuous_const.mul ((hc.comp continuous_real_toNNReal).sub continuous_const))
  exact ((by fun_prop : Continuous (fun t : ℝ≥0 ↦ Real.exp (ν*t))).mul
    (continuous_const.mul (hc.sub continuous_const))).sub
    ((intervalIntegral.continuous_primitive (fun a b ↦ hi.intervalIntegrable a b)
      (a := (0 : ℝ))).comp NNReal.continuous_coe)

theorem integralProcess_gaussian (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ} (hν : 0 ≤ ν) (G : ℝ) :
    IsGaussianProcess (integralProcess ν G (B ())) μ := by
  classical
  constructor
  intro I
  let T := I.sup id
  have hg := wiener_family_gaussian (hB.brownian ()).toIsPreBrownianReal T (expCutLp hν G T)
  apply (hg.hasGaussianLaw I).congr
  filter_upwards [ae_all_iff.mpr (fun t : I ↦ integralProcess_eq_wiener hB hν G
    (show (t : ℝ≥0) ≤ T from Finset.le_sup (f := id) t.property))] with ω hω
  funext t
  exact (hω t).symm

theorem wiener_mean_zero {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ)
    (T : ℝ≥0) (f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ)))) :
    ∫ ω, wienerIntegralLp W hW T f ω ∂μ = 0 := by
  have hl : HasLaw (wienerIntegralLp W hW T f) (gaussianReal 0 (‖f‖^2).toNNReal) μ :=
    ⟨(Lp.aestronglyMeasurable _).aemeasurable,wienerIntegralLp_map_eq_gaussianReal hW T f⟩
  exact hl.integral_eq.trans integral_id_gaussianReal

theorem integralProcess_mean (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ} (hν : 0 ≤ ν) (G : ℝ) (s : ℝ≥0) :
    ∫ ω, integralProcess ν G (B ()) s ω ∂μ = 0 := by
  rw [integral_congr_ae (integralProcess_eq_wiener hB hν G (le_refl s))]
  exact wiener_mean_zero _ _ _

theorem integralProcess_covariance (hB : BrownianFiltration μ ℱ B)
    {ν : ℝ} (hν : 0 < ν) (G : ℝ) (s t : ℝ≥0) :
    cov[integralProcess ν G (B ()) s,integralProcess ν G (B ()) t;μ] =
      clock ν G (min s t) := by
  let T := max s t
  let f := expCutLp hν.le G T s
  let g := expCutLp hν.le G T t
  let F := wienerIntegralLp (B ()) (hB.brownian ()).toIsPreBrownianReal T
  let L : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (T : ℝ))) →ₗᵢ[ℝ] Lp ℝ 2 μ :=
    { toLinearMap := F.toLinearMap
      norm_map' := wienerIntegralLp_norm (hB.brownian ()).toIsPreBrownianReal T }
  have he := L.inner_map_map f g
  change ⟪F f,F g⟫_ℝ = ⟪f,g⟫_ℝ at he
  rw [expCut_inner hν G (le_max_left _ _)] at he
  rw [L2.inner_def] at he
  simp only [RCLike.inner_apply,conj_trivial] at he
  rw [covariance,integralProcess_mean hB hν.le G s,integralProcess_mean hB hν.le G t]
  simp only [sub_zero]
  rw [← he]
  apply integral_congr_ae
  filter_upwards [integralProcess_eq_wiener hB hν.le G (le_max_left s t),
    integralProcess_eq_wiener hB hν.le G (le_max_right s t)] with ω hs ht
  change integralProcess ν G (B ()) s ω = F f ω at hs
  change integralProcess ν G (B ()) t ω = F g ω at ht
  rw [hs,ht,mul_comm]

/-- The inverse-clock transformed driver. It is defined on the whole nonnegative axis. -/
def clockBrownian {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G)
    (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : Ω → ℝ :=
  integralProcess ν G W (inverseClock hν hG s)

/-- Process law of the integrating-factor driver at its inverse exponential clock.
Joint Gaussianity, its Brownian covariance, and continuity are all derived here. -/
theorem clockBrownian_isBrownian (hB : BrownianFiltration μ ℱ B)
    {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G) :
    IsBrownianReal (clockBrownian hν hG (B ())) μ := by
  have hg := (integralProcess_gaussian hB hν.le G).comp_right (inverseClock hν hG)
  refine ⟨hg.isPreBrownianReal_of_covariance (fun t ↦ ?_) (fun s t hst ↦ ?_),?_⟩
  · exact integralProcess_mean hB hν.le G _
  · have hi : inverseClock hν hG s ≤ inverseClock hν hG t := by
      apply (clockNN_strictMono hν hG).le_iff_le.mp
      simpa only [clock_inverse] using hst
    change cov[integralProcess ν G (B ()) (inverseClock hν hG s),
      integralProcess ν G (B ()) (inverseClock hν hG t);μ] = (s : ℝ)
    rw [integralProcess_covariance hB hν G,
      min_eq_left (show (inverseClock hν hG s : ℝ) ≤ inverseClock hν hG t from hi)]
    exact congrArg NNReal.toReal (clock_inverse hν hG s)
  · filter_upwards [(hB.brownian ()).cont] with ω hc
    exact (integralProcess_continuous ν G hc).comp (inverseClock_continuous hν hG)

omit mΩ in
theorem clockBrownian_continuous {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hc : Continuous (fun t ↦ W t ω)) :
    Continuous (fun t ↦ clockBrownian hν hG W t ω) :=
  (integralProcess_continuous ν G hc).comp (inverseClock_continuous hν hG)

omit mΩ in
theorem integralProcess_clock {ν G : ℝ} (hν : 0 < ν) (hG : 0 < G)
    (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    integralProcess ν G W t ω = clockBrownian hν hG W (clockNN hν G t) ω := by
  simp only [clockBrownian,inverse_clock]

end
end MindFormal.ReflectedOU
