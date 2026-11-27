import MindFormal.Tools.A617Transaction.Held
import MindFormal.Tools.A617Transaction.Gaussian
import MindFormal.Tools.ExponentialIntegral
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false

namespace MindFormal.A617Transaction.HeldGaussian
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal InnerProductSpace
open ItoFiltration
variable {N : ℕ}

open MindFormal.A617Market

/-- The source's full-pattern rank-one projector, as an ordinary linear map. -/
def patternProjection (F : Fin N → ℝ) : Module.End ℝ (Fin N → ℝ) where
  toFun v := fun i ↦ F i / (∑ j, F j ^ 2) * ∑ j, F j * v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have he : (∑ j, F j * (c * v j)) = c * ∑ j, F j * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [he]
    ring


def heldValueMap (F : Fin N → ℝ) (eta tau delivery t : ℝ) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ v i + F i / (∑ j, F j ^ 2) *
    (tau * delivery - ∑ j, F j * v j) *
      (1 - Real.exp (-(eta * (∑ j, F j ^ 2) / tau) * t))


theorem pattern_projection_dot (F v : Fin N → ℝ) (hS : ∑ i, F i ^ 2 ≠ 0) :
    (∑ i, F i * patternProjection F v i) = ∑ i, F i * v i := by
  change (∑ i, F i * (F i / (∑ j, F j ^ 2) * ∑ j, F j * v j)) = _
  calc
    _ = (∑ i, F i ^ 2) / (∑ j, F j ^ 2) * ∑ j, F j * v j := by
      simp only [Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = _ := by rw [div_self hS, one_mul]

theorem pattern_projection_orthogonal (F v : Fin N → ℝ) (hS : ∑ i, F i ^ 2 ≠ 0) :
    (∑ i, (v i - patternProjection F v i) * patternProjection F v i) = 0 := by
  have hdot : (∑ i, F i * (v i - patternProjection F v i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, pattern_projection_dot F v hS, sub_self]
  calc
    _ = ((∑ j, F j * v j) / (∑ j, F j ^ 2)) *
        ∑ i, F i * (v i - patternProjection F v i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ * (F i / _ * _) = _
      ring
    _ = 0 := by rw [hdot, mul_zero]

/-- Adapted from the installed L50 calculation with its lower-layer dependencies.
One element's full perpendicular and parallel time loadings. -/
def allocationLoading {gamma : ℝ} (hg : 0 < gamma) (H : ℝ≥0)
    (sigma : ℝ) (P Q : Fin N → ℝ) (i : Fin N) :
    Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H)) :=
  sigma • ((memLp_const (Q i)).toLp (fun _ ↦ Q i) + expWeightLp hg.le H (P i))

theorem allocation_loading_coe {gamma : ℝ} (hg : 0 < gamma) (H : ℝ≥0)
    (sigma : ℝ) (P Q : Fin N → ℝ) (i : Fin N) :
    ⇑(allocationLoading hg H sigma P Q i) =ᵐ[volume.restrict (Ioc (0 : ℝ) H)]
      fun s ↦ sigma * (Q i + expWeight gamma H s * P i) := by
  filter_upwards [Lp.coeFn_smul sigma
      ((memLp_const (Q i)).toLp (fun _ ↦ Q i) + expWeightLp hg.le H (P i)),
    Lp.coeFn_add ((memLp_const (Q i)).toLp (fun _ ↦ Q i)) (expWeightLp hg.le H (P i)),
    (memLp_const (Q i) : MemLp (fun _ : ℝ ↦ Q i) 2
      (volume.restrict (Ioc (0 : ℝ) H))).coeFn_toLp,
    (memLp_expWeight hg.le H (P i)).coeFn_toLp] with s h1 h2 h3 h4
  change (sigma • ((memLp_const (Q i)).toLp (fun _ ↦ Q i) +
    expWeightLp hg.le H (P i)) :
      Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) H))) s = _
  change expWeightLp hg.le H (P i) s = _ at h4
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, h4]

theorem allocation_loading_energy {gamma : ℝ} (hg : 0 < gamma) (H : ℝ≥0)
    (sigma : ℝ) (P Q : Fin N → ℝ) (hPQ : ∑ i, Q i * P i = 0) :
    (∑ i, ‖allocationLoading hg H sigma P Q i‖ ^ 2) =
      sigma ^ 2 * ((H : ℝ) * (∑ i, Q i ^ 2) +
        ((1 - Real.exp (-2 * gamma * H)) / (2 * gamma)) * (∑ i, P i ^ 2)) := by
  let f := allocationLoading hg H sigma P Q
  have he (i : Fin N) : ‖f i‖ ^ 2 = ∫ s in Ioc (0 : ℝ) H, (f i s) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hi : (∑ i, ‖f i‖ ^ 2) = ∫ s in Ioc (0 : ℝ) H,
      sigma ^ 2 * ((∑ i, Q i ^ 2) + expWeight gamma H s ^ 2 * ∑ i, P i ^ 2) := by
    simp_rw [he]
    rw [← integral_finsetSum _ (fun i _ ↦ (Lp.memLp (f i)).integrable_sq)]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr fun i ↦ allocation_loading_coe hg H sigma P Q i]
      with s hs
    simp_rw [show ∀ i, f i s = sigma * (Q i + expWeight gamma H s * P i) from hs]
    calc
      _ = sigma ^ 2 * ((∑ i, Q i ^ 2) +
          2 * expWeight gamma H s * (∑ i, Q i * P i) +
          expWeight gamma H s ^ 2 * (∑ i, P i ^ 2)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [hPQ]; ring
  rw [hi, integral_const_mul, integral_add]
  · rw [integral_const, integral_mul_const, expWeight_energy hg H]
    simp [H.coe_nonneg, mul_comm]
  · exact integrable_const _
  · exact (((by unfold expWeight; fun_prop :
      Continuous (fun s : ℝ ↦ expWeight gamma H s ^ 2)).intervalIntegrable
        (μ := volume) 0 H).1).mul_const _

/-- The mean read is computed from III's held maps, before any Gaussian calculation. -/
def allocationMean {A : Type*} [Fintype A] (F : Fin N → ℝ)
    (ell v0 : A → Fin N → ℝ) (eta tau delivery : A → ℝ) (h : ℝ) : ℝ :=
  ∑ a, ∑ i, ell a i * heldValueMap F (eta a) (tau a) (delivery a) h (v0 a) i

theorem allocation_mean_formula {A : Type*} [Fintype A] (F : Fin N → ℝ)
    (ell v0 : A → Fin N → ℝ) (eta tau delivery : A → ℝ) (h : ℝ) :
    allocationMean F ell v0 eta tau delivery h =
      (∑ a, ∑ i, ell a i * v0 a i) +
      ∑ a, ((∑ i, ell a i * F i) / (∑ i, F i ^ 2)) *
        (tau a * delivery a - ∑ i, F i * v0 a i) *
          (1 - Real.exp (-(eta a * (∑ i, F i ^ 2) / tau a) * h)) := by
  unfold allocationMean heldValueMap
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The zero-variance sign convention, without an assumed sign chance. -/
theorem gaussian_zero_positive_chance {Ω : Type*} [MeasurableSpace Ω]
    {mu : Measure Ω} {X : Ω → ℝ} {m : ℝ}
    (hX : HasLaw X (gaussianReal m 0) mu) :
    mu.real {z | 0 < X z} = if 0 < m then 1 else 0 := by
  rw [hX.measureReal_eq measurableSet_Ioi, gaussianReal_zero_var]
  by_cases hm : 0 < m <;> simp [Measure.real, Set.indicator, hm]


/-- TX1.8's scalar projection of the held Gaussian construction. The sources are
the existing joint Brownian family, indexed by value element and content. -/
theorem gaussian_allocation_read {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    {mu : Measure Ω} [IsProbabilityMeasure mu]
    {filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : A × Fin N → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration mu filtration B) (H : ℝ≥0)
    (F : Fin N → ℝ) (ell v0 : A → Fin N → ℝ)
    (eta tau delivery sigma : A → ℝ) (hS : ∑ i, F i ^ 2 ≠ 0)
    (hg : ∀ a, 0 < eta a * (∑ i, F i ^ 2) / tau a) :
    let P := fun a ↦ patternProjection F (ell a)
    let Q := fun a ↦ ell a - P a
    let f := fun p : A × Fin N ↦ allocationLoading (hg p.1) H (sigma p.1) (P p.1) (Q p.1) p.2
    let m := allocationMean F ell v0 eta tau delivery H
    let V := ∑ a, sigma a ^ 2 * ((H : ℝ) * (∑ i, Q a i ^ 2) +
      ((1 - Real.exp (-2 * (eta a * (∑ i, F i ^ 2) / tau a) * H)) /
        (2 * (eta a * (∑ i, F i ^ 2) / tau a))) * (∑ i, P a i ^ 2))
    let X := fun z ↦ m + itoVec hB H (fun p ↦ deterministicLp H (f p)) z
    HasLaw X (gaussianReal m V.toNNReal) mu ∧ (∫ z, X z ∂mu) = m ∧ Var[X; mu] = V ∧
      (0 < V → mu.real {z | 0 < X z} = normalCDF (m / Real.sqrt V)) ∧
      (V = 0 → mu.real {z | 0 < X z} = if 0 < m then 1 else 0) := by
  intro P Q f m V X
  have he : (∑ p, ‖f p‖ ^ 2) = V := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    exact allocation_loading_energy (hg a) H (sigma a) (P a) (Q a)
      (pattern_projection_orthogonal F (ell a) hS)
  have hV : 0 ≤ V := he ▸ Finset.sum_nonneg fun p _ ↦ sq_nonneg ‖f p‖
  have hX : HasLaw X (gaussianReal m V.toNNReal) mu := by
    simpa only [X, he, zero_add] using
      gaussianReal_const_add (itoVec_deterministic_hasLaw hB H f) m
  refine ⟨hX, ?_, ?_, ?_, ?_⟩
  · exact hX.integral_eq.trans integral_id_gaussianReal
  · rw [hX.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hV]
  · intro hp
    simpa only [Real.coe_toNNReal _ hV] using
      gaussian_positive_chance hX (ne_of_gt (Real.toNNReal_pos.mpr hp))
  · intro hz
    exact gaussian_zero_positive_chance (by simpa only [hz, Real.toNNReal_zero] using hX)

/-- The propagated entering read is the adjoint held map, separately at
each element's rate. This is a linear functional of the original bank. -/
def allocationEnteringRead {A : Type*} [Fintype A] (F : Fin N → ℝ)
    (ell : A → Fin N → ℝ) (eta tau : A → ℝ) (H : ℝ) :
    ((A × Fin N) → ℝ) →L[ℝ] ℝ :=
  ∑ p : A × Fin N,
    (ell p.1 p.2 - (1 - Real.exp (-(eta p.1 * (∑ i, F i ^ 2) / tau p.1) * H)) *
      patternProjection F (ell p.1) p.2) • ContinuousLinearMap.proj p

/-- TX1.8/TX3.3's additional entering Gaussian uncertainty. Its propagated
variance is added to the freshly computed innovation variance; independence
is derived from time-zero measurability and the joint Brownian filtration. -/
theorem gaussian_allocation_initial {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    {mu : Measure Ω} [IsProbabilityMeasure mu]
    {filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {B : A × Fin N → ℝ≥0 → Ω → ℝ}
    (hB : BrownianFiltration mu filtration B) (H : ℝ≥0)
    (F : Fin N → ℝ) (ell : A → Fin N → ℝ) (eta tau sigma : A → ℝ)
    (hS : ∑ i, F i ^ 2 ≠ 0) (hg : ∀ a, 0 < eta a * (∑ i, F i ^ 2) / tau a)
    (v0 : Ω → (A × Fin N) → ℝ) (h0 : Measurable[filtration 0] v0)
    (hgauss : HasGaussianLaw v0 mu) (deliveredMean : ℝ) :
    let P := fun a ↦ patternProjection F (ell a)
    let Q := fun a ↦ ell a - P a
    let f := fun p : A × Fin N ↦ allocationLoading (hg p.1) H (sigma p.1) (P p.1) (Q p.1) p.2
    let Z := allocationEnteringRead F ell eta tau H ∘ v0
    let V := ∑ a, sigma a ^ 2 * ((H : ℝ) * (∑ i, Q a i ^ 2) +
      ((1 - Real.exp (-2 * (eta a * (∑ i, F i ^ 2) / tau a) * H)) /
        (2 * (eta a * (∑ i, F i ^ 2) / tau a))) * (∑ i, P a i ^ 2))
    let X := fun z ↦ deliveredMean + Z z +
      itoVec hB H (fun p ↦ deterministicLp H (f p)) z
    IndepFun Z (itoVec hB H (fun p ↦ deterministicLp H (f p))) mu ∧
    HasLaw X (gaussianReal (deliveredMean + ∫ z, Z z ∂mu)
      (Var[Z; mu].toNNReal + V.toNNReal)) mu ∧
    Var[X; mu] = Var[Z; mu] + V := by
  intro P Q f Z V X
  have he : (∑ p, ‖f p‖ ^ 2) = V := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦
      allocation_loading_energy (hg a) H (sigma a) (P a) (Q a)
        (pattern_projection_orthogonal F (ell a) hS)
  have hV : 0 ≤ V := he ▸ Finset.sum_nonneg fun p _ ↦ sq_nonneg ‖f p‖
  have hZ := hgauss.map (allocationEnteringRead F ell eta tau H)
  have hlZ : HasLaw Z (gaussianReal (∫ z, Z z ∂mu) Var[Z; mu].toNNReal) mu :=
    ⟨hZ.aemeasurable, hZ.map_eq_gaussianReal⟩
  have hi := itoVec_deterministic_indep_start hB H
    ((allocationEnteringRead F ell eta tau H).measurable.comp h0) f
  have hlN : HasLaw (itoVec hB H (fun p ↦ deterministicLp H (f p)))
      (gaussianReal 0 V.toNNReal) mu := by
    simpa only [he] using itoVec_deterministic_hasLaw hB H f
  have hl : HasLaw (fun z ↦ Z z + itoVec hB H (fun p ↦ deterministicLp H (f p)) z)
      (gaussianReal (∫ z, Z z ∂mu) (Var[Z; mu].toNNReal + V.toNNReal)) mu := by
    refine ⟨hlZ.aemeasurable.add hlN.aemeasurable, ?_⟩
    simpa only [add_zero, Pi.add_def, Z] using
      gaussianReal_add_gaussianReal_of_indepFun hi hlZ hlN
  have hx : HasLaw X (gaussianReal (deliveredMean + ∫ z, Z z ∂mu)
      (Var[Z; mu].toNNReal + V.toNNReal)) mu := by
    simpa only [X, Pi.add_apply, add_assoc, add_comm (∫ z, Z z ∂mu) deliveredMean] using
      gaussianReal_const_add hl deliveredMean
  refine ⟨hi, hx, ?_⟩
  rw [hx.variance_eq, variance_id_gaussianReal, NNReal.coe_add,
    Real.coe_toNNReal _ (variance_nonneg _ _), Real.coe_toNNReal _ hV]


end
end MindFormal.A617Transaction.HeldGaussian
