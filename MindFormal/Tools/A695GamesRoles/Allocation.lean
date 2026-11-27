import MindFormal.Tools.A617Transaction.HeldGaussian
import Mathlib.Probability.Moments.Covariance

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter ItoFiltration
open A617Transaction A617Transaction.HeldGaussian
open scoped NNReal BigOperators InnerProductSpace

/-- The zero-rate branch is the length of the same exposure interval. -/
def exposureIntegral (H : ℝ≥0) (z : ℝ) : ℝ :=
  if z = 0 then H else (1-Real.exp (-z*H))/z

theorem expWeight_integral {z : ℝ} (hz : 0 ≤ z) (H : ℝ≥0) :
    (∫ s in Ioc (0 : ℝ) H, expWeight z H s) = exposureIntegral H z := by
  by_cases h : z = 0
  · simp [h, expWeight, exposureIntegral, H.coe_nonneg]
  · have hp : 0 < z/2 := half_pos (lt_of_le_of_ne hz (Ne.symm h))
    have he : (fun s : ℝ ↦ expWeight z H s) =
        fun s ↦ expWeight (z/2) H s ^ 2 := by
      funext s
      unfold expWeight
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he, expWeight_energy hp H]
    simp only [exposureIntegral, ite_eq_right h]
    rw [show (-2:ℝ)*(z/2) = -z by ring, show (2:ℝ)*(z/2)=z by ring]

theorem expWeightLp_inner {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (H : ℝ≥0) (x y : ℝ) :
    ⟪expWeightLp ha H x, expWeightLp hb H y⟫_ℝ =
      x*y*exposureIntegral H (a+b) := by
  rw [L2.inner_def]
  have he : (fun s ↦ ⟪expWeightLp ha H x s, expWeightLp hb H y s⟫_ℝ) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) H)] fun s ↦ x*y*expWeight (a+b) H s := by
    filter_upwards [(memLp_expWeight ha H x).coeFn_toLp,
      (memLp_expWeight hb H y).coeFn_toLp] with s hs ht
    change expWeightLp ha H x s = _ at hs
    change expWeightLp hb H y s = _ at ht
    rw [hs, ht, RCLike.inner_apply, conj_trivial]
    have hk : expWeight a H s * expWeight b H s = expWeight (a+b) H s := by
      unfold expWeight
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = x*y*(expWeight a H s*expWeight b H s) := by ring
      _ = _ := by rw [hk]
  rw [integral_congr_ae he, integral_const_mul, expWeight_integral (add_nonneg ha hb) H]

/-- Each mode may be a different block and a different rate. Mode zero
is the orthogonal projection, rate zero; mode one is the pattern projection.
All modes use the SAME original Brownian source index J. -/
def allocationRow {Mode J : Type*} [Fintype Mode]
    (rate : Mode → ℝ) (nonnegative : ∀ i, 0 ≤ rate i) (H : ℝ≥0)
    (loading : Mode → J → ℝ) (j : J) :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)) :=
  ∑ i, expWeightLp (nonnegative i) H (loading i j)

def allocationEnergy {Mode J : Type*} [Fintype Mode] [Fintype J]
    (rate : Mode → ℝ) (H : ℝ≥0) (loading : Mode → J → ℝ) : ℝ :=
  ∑ i, ∑ k, exposureIntegral H (rate i+rate k) * ∑ j, loading i j*loading k j

theorem allocation_cross_energy {Mode J : Type*} [Fintype Mode] [Fintype J]
    (rate : Mode → ℝ) (nonnegative : ∀ i, 0 ≤ rate i) (H : ℝ≥0)
    (loading : Mode → J → ℝ) :
    (∑ j, ‖allocationRow rate nonnegative H loading j‖ ^ 2) =
      allocationEnergy rate H loading := by
  classical
  unfold allocationRow allocationEnergy
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expWeightLp_inner]
  calc
    _ = ∑ i, ∑ k, ∑ j,
        loading i j * loading k j * exposureIntegral H (rate i+rate k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The original cross-block covariance is a contraction of shared
loadings. No diagonal-block or independent-kind assumption is introduced. -/
theorem projected_original_covariance {I J : Type*} [Fintype I] [Fintype J]
    (P Q : I → ℝ) (sigma tau : I → J → ℝ) :
    (∑ j, (∑ i, P i*sigma i j)*(∑ k, Q k*tau k j)) =
      ∑ i, ∑ k, P i*(∑ j, sigma i j*tau k j)*Q k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, (P i*sigma i j)*(Q k*tau k j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ j, (P i*sigma i j)*(Q k*tau k j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

/-- PM3.5 for EVERY projected linear read. Arbitrary selected entering
laws transport their first two moments. A Gaussian sign formula is
concluded only in the additional Gaussian entering branch. -/
theorem allocation_moments {Mode : Type*} [Fintype Mode]
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (rate : Mode → ℝ) (nonnegative : ∀ i, 0 ≤ rate i)
    (loading : Mode → J → ℝ) (Z : Ω → ℝ)
    (known : Measurable[ℱ 0] Z) (square : MemLp Z 2 μ) (delivered : ℝ) :
    let f := allocationRow rate nonnegative H loading
    let innovation := itoVec hB H (fun j ↦ deterministicLp H (f j))
    let X := fun ω ↦ delivered+Z ω+innovation ω
    let V := allocationEnergy rate H loading
    IndepFun Z innovation μ ∧
    (∫ ω, X ω ∂μ) = delivered+(∫ ω, Z ω ∂μ) ∧
    Var[X; μ] = Var[Z; μ]+V ∧
    (HasGaussianLaw Z μ →
      HasLaw X (gaussianReal (delivered+∫ ω, Z ω ∂μ)
        (Var[Z; μ].toNNReal+V.toNNReal)) μ ∧
      (0 < Var[Z; μ]+V → μ.real {ω | 0 < X ω} =
        A617Market.normalCDF ((delivered+∫ ω, Z ω ∂μ)/Real.sqrt (Var[Z; μ]+V))) ∧
      (Var[Z; μ]+V = 0 → μ.real {ω | 0 < X ω} =
        if 0 < delivered+∫ ω, Z ω ∂μ then 1 else 0)) := by
  intro f innovation X V
  have he : (∑ j, ‖f j‖ ^ 2) = V := allocation_cross_energy rate nonnegative H loading
  have hv : 0 ≤ V := he ▸ Finset.sum_nonneg (fun j _ ↦ sq_nonneg _)
  have hi : IndepFun Z innovation μ := itoVec_deterministic_indep_start hB H known f
  have hn : HasLaw innovation (gaussianReal 0 V.toNNReal) μ := by
    simpa only [he] using itoVec_deterministic_hasLaw hB H f
  have hm : (∫ ω, innovation ω ∂μ) = 0 := integral_itoVec_zero hB H _
  have hsq : MemLp innovation 2 μ := Lp.memLp _
  have hint : Integrable Z μ := square.integrable (by norm_num)
  have hvn : Var[innovation; μ] = V := by
    rw [hn.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv]
  refine ⟨hi, ?_, ?_, ?_⟩
  · have ha := integral_add ((integrable_const delivered).add hint)
      (hsq.integrable (by norm_num))
    have hb := integral_add (integrable_const delivered) hint
    dsimp only [Pi.add_apply] at ha hb
    change (∫ ω, delivered+Z ω+innovation ω ∂μ) = _
    rw [ha, hb, hm]
    simp
  · have ha := hi.variance_add square hsq
    have hc := variance_add_const (square.add hsq).aestronglyMeasurable delivered
    dsimp only [Pi.add_apply] at ha hc
    have hx : X = fun ω ↦ (Z ω+innovation ω)+delivered := by funext ω; dsimp [X]; ring
    rw [hx, hc, ha, hvn]
  · intro hg
    have hz : HasLaw Z (gaussianReal (∫ ω, Z ω ∂μ) Var[Z; μ].toNNReal) μ :=
      ⟨hg.aemeasurable, hg.map_eq_gaussianReal⟩
    have hzN : HasLaw (fun ω ↦ Z ω+innovation ω)
        (gaussianReal (∫ ω, Z ω ∂μ) (Var[Z; μ].toNNReal+V.toNNReal)) μ := by
      refine ⟨hz.aemeasurable.add hn.aemeasurable, ?_⟩
      simpa only [add_zero, Pi.add_def] using gaussianReal_add_gaussianReal_of_indepFun hi hz hn
    have hx : HasLaw X (gaussianReal (delivered+∫ ω, Z ω ∂μ)
        (Var[Z; μ].toNNReal+V.toNNReal)) μ := by
      simpa only [X, add_assoc, add_comm delivered] using gaussianReal_const_add hzN delivered
    have hvtotal : ((Var[Z; μ].toNNReal+V.toNNReal : ℝ≥0) : ℝ) = Var[Z; μ]+V := by
      simp only [NNReal.coe_add, Real.coe_toNNReal _ (variance_nonneg _ _), Real.coe_toNNReal _ hv]
    refine ⟨hx, ?_, ?_⟩
    · intro hp
      simpa only [hvtotal] using A617Market.gaussian_positive_chance hx
        (by intro hzero; rw [hzero, NNReal.coe_zero] at hvtotal; linarith)
    · intro hp
      have hv0 : Var[Z; μ].toNNReal+V.toNNReal = 0 := by exact_mod_cast hvtotal.trans hp
      exact gaussian_zero_positive_chance (by simpa only [hv0] using hx)

end
end MindFormal.A695GamesRoles
