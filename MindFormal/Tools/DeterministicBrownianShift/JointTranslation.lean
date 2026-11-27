import MindFormal.Tools.DeterministicBrownianShift.GaussianDensity
set_option linter.style.header false

/-! Translation of the completed deterministic joint integral by its Gaussian
likelihood. The covariance is derived from the integrand Hilbert spaces. -/

namespace MindFormal.DeterministicBrownianShift
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- 02.20 / 03.19: equality with an everywhere finite Gaussian real MGF
identifies the probability law, including zero variance. Complex analytic
continuation and uniqueness of characteristic functions discharge the step. -/
theorem hasLaw_of_gaussian_mgf [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (m : ℝ) (v : ℝ≥0)
    (h : mgf X μ = fun t ↦ Real.exp (m * t + (v : ℝ) * t ^ 2 / 2)) :
    HasLaw X (gaussianReal m v) μ := by
  have he : mgf X μ = mgf id (gaussianReal m v) := by
    rw [mgf_id_gaussianReal]
    exact h
  have hs : integrableExpSet X μ = Set.univ := by
    rw [integrableExpSet_eq_of_mgf he, integrableExpSet_id_gaussianReal]
  have hc : complexMGF X μ = complexMGF id (gaussianReal m v) := by
    funext z
    exact eqOn_complexMGF_of_mgf he (by simp [hs])
  refine ⟨hX, ?_⟩
  simpa using Measure.ext_of_complexMGF_eq hX aemeasurable_id hc

namespace Joint
open ItoFiltration
variable {J : Type*} [Fintype J] [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- 02.20 / 03.19: the completed joint deterministic integral is a
continuous linear operator on the finite family of time-L² integrands.
It uses the original common-filtration integral on every coordinate. -/
def linearIntegral (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0) :
    (J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) →L[ℝ] Lp ℝ 2 μ :=
  ∑ j, (ito hB j H).comp
    ((deterministicLp H).toContinuousLinearMap.comp (ContinuousLinearMap.proj j))

/-- 02.20 / 03.19: the linear operator is exactly the actual sum of
deterministic Itô integrals, rather than another Gaussian realization. -/
theorem linearIntegral_eq (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) :
    linearIntegral hB H f = itoVec hB H (fun j ↦ deterministicLp H (f j)) := by
  simp [linearIntegral, itoVec]

/-- 02.20 / 03.19: covariance of two deterministic joint source
integrals is the sum of the actual time-L² inner products. -/
def covariance (H : ℝ≥0)
    (f g : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) : ℝ :=
  ∑ j, ⟪f j, g j⟫_ℝ

/-- 02.20 / 03.19: the exact energy of every affine integrand yields
the cross term needed by finite-energy translation; no covariance is assumed. -/
theorem energy_add_smul (H : ℝ≥0)
    (f g : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) (a : ℝ) :
    (energy H (f + a • g) : ℝ) =
      (energy H f : ℝ) + 2 * a * covariance H f g + a ^ 2 * (energy H g : ℝ) := by
  simp only [energy_coe, covariance, Pi.add_apply, Pi.smul_apply,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- 02.20 / 03.19: the operator's realized values preserve linearity
on a common probability-one event for each affine integrand pair. -/
theorem linearIntegral_add_smul_ae (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f g : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) (a : ℝ) :
    (linearIntegral hB H (f + a • g) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ linearIntegral hB H f ω + a * linearIntegral hB H g ω := by
  rw [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (linearIntegral hB H f) (a • linearIntegral hB H g),
    Lp.coeFn_smul a (linearIntegral hB H g)] with ω h₁ h₂
  simpa [h₂] using h₁

/-- 02.20 / 03.19: under its constructed likelihood, every completed
joint deterministic integral has the translated Gaussian MGF with its full
covariance and unchanged variance. This calculates the weighted integral. -/
theorem mgf_linearIntegral_tilt (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f g : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) (a : ℝ) :
    mgf (linearIntegral hB H g)
      (tilt μ (linearIntegral hB H f) (energy H f)) a =
      Real.exp (covariance H f g * a + (energy H g : ℝ) * a ^ 2 / 2) := by
  have hf : HasLaw (linearIntegral hB H f) (gaussianReal 0 (energy H f)) μ := by
    simpa only [linearIntegral_eq] using integral_hasLaw hB H f
  have hfg : HasLaw
      (fun ω ↦ linearIntegral hB H f ω + a * linearIntegral hB H g ω)
      (gaussianReal 0 (energy H (f + a • g))) μ := by
    have h := integral_hasLaw hB H (f + a • g)
    rw [← linearIntegral_eq] at h
    exact h.congr (linearIntegral_add_smul_ae hB H f g a).symm
  have hm : AEMeasurable
      (fun ω ↦ ENNReal.ofReal (density (linearIntegral hB H f) (energy H f) ω)) μ :=
    ((hf.aemeasurable.sub_const ((energy H f : ℝ) / 2)).exp.ennreal_ofReal)
  rw [mgf, tilt, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _ _ _).le, smul_eq_mul]
  have he (ω : Ω) :
      density (linearIntegral hB H f) (energy H f) ω *
          Real.exp (a * linearIntegral hB H g ω) =
        Real.exp (1 * (linearIntegral hB H f ω + a * linearIntegral hB H g ω) +
          (-(energy H f : ℝ) / 2)) := by
    rw [density, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_affine hfg, energy_add_smul]
  congr 1
  ring

/-- 02.20 / 03.19: the likelihood translates the law of every actual
joint deterministic integral by its computed covariance, retaining exactly
its original variance. No shifted law or density moment is supplied. -/
theorem linearIntegral_tilt_hasLaw (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f g : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) :
    HasLaw (linearIntegral hB H g)
      (gaussianReal (covariance H f g) (energy H g))
      (tilt μ (linearIntegral hB H f) (energy H f)) := by
  have hf : HasLaw (linearIntegral hB H f) (gaussianReal 0 (energy H f)) μ := by
    simpa only [linearIntegral_eq] using integral_hasLaw hB H f
  let := tilt_isProbabilityMeasure hf
  apply hasLaw_of_gaussian_mgf
    ((Lp.aestronglyMeasurable _).aemeasurable.mono_ac (tilt_equivalent hf).1)
  funext a
  exact mgf_linearIntegral_tilt hB H f g a

/-- 02.20 / 03.19: covariance with a fixed finite-energy control is
a linear functional of the tested deterministic joint integrand. -/
def covarianceMap (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) :
    (J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) →ₗ[ℝ] ℝ where
  toFun := covariance H f
  map_add' g h := by simp [covariance, inner_add_right, Finset.sum_add_distrib]
  map_smul' a g := by simp [covariance, real_inner_smul_right, Finset.mul_sum]

/-- 02.20 / 03.19: a linear projection on finitely many real coordinates
is its explicit finite coordinate sum; this also includes the empty family. -/
theorem projection_sum {K : Type*} [Fintype K] [DecidableEq K]
    (L : (K → ℝ) →L[ℝ] ℝ) (x : K → ℝ) :
    L x = ∑ k, L (Pi.single k 1) * x k := by
  classical
  have hx : x = ∑ k, x k • Pi.single k (1 : ℝ) := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  conv_lhs => rw [hx, map_sum]
  simp [mul_comm]

/-- 02.20 / 03.19: every finite family of actual deterministic integrals,
after subtracting the computed covariance under the likelihood, has its
original joint law. All linear projections are proved, not only marginals. -/
theorem finite_integrals_tilt_identDistrib {K : Type*} [Finite K]
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ))))
    (g : K → J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ)))) :
    IdentDistrib
      (fun ω k ↦ linearIntegral hB H (g k) ω - covariance H f (g k))
      (fun ω k ↦ linearIntegral hB H (g k) ω)
      (tilt μ (linearIntegral hB H f) (energy H f)) μ := by
  classical
  let := Fintype.ofFinite K
  let I := linearIntegral hB H
  let ν := tilt μ (I f) (energy H f)
  have hf : HasLaw (I f) (gaussianReal 0 (energy H f)) μ := by
    simpa only [I, linearIntegral_eq] using integral_hasLaw hB H f
  let := tilt_isProbabilityMeasure hf
  have hac : ν ≪ μ := (tilt_equivalent hf).1
  have hx : AEMeasurable (fun ω k ↦ I (g k) ω - covariance H f (g k)) ν :=
    AEMeasurable.of_eval fun k ↦
      ((Lp.aestronglyMeasurable _).aemeasurable.mono_ac hac).sub_const _
  have hy : AEMeasurable (fun ω k ↦ I (g k) ω) μ :=
    AEMeasurable.of_eval fun k ↦ (Lp.aestronglyMeasurable _).aemeasurable
  refine ⟨hx, hy, Measure.ext_of_charFunDual ?_⟩
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hx,
    AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hy]
  let a : K → ℝ := fun k ↦ L (Pi.single k 1)
  let h := ∑ k, a k • g k
  have hi : (I h : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ k, a k * I (g k) ω := by
    dsimp only [h]
    rw [map_sum]
    simp only [map_smul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ a k • I (g k)),
      ae_all_iff.mpr fun k ↦ Lp.coeFn_smul (a k) (I (g k))] with ω h₁ h₂
    simpa only [Pi.smul_apply, smul_eq_mul, h₂] using h₁
  have hc : covariance H f h = ∑ k, a k * covariance H f (g k) := by
    change covarianceMap H f h = _
    simp only [h, map_sum, map_smul, smul_eq_mul]
    rfl
  have hν : HasLaw (fun ω ↦ I h ω - covariance H f h)
      (gaussianReal 0 (energy H h)) ν := by
    simpa using gaussianReal_sub_const (linearIntegral_tilt_hasLaw hB H f h)
      (covariance H f h)
  have hμ : HasLaw (I h) (gaussianReal 0 (energy H h)) μ := by
    simpa only [I, linearIntegral_eq] using integral_hasLaw hB H h
  have hν' : HasLaw (L ∘ (fun ω k ↦ I (g k) ω - covariance H f (g k)))
      (gaussianReal 0 (energy H h)) ν := hν.congr (by
    filter_upwards [hac.ae_le hi] with ω hω
    change L (fun k ↦ I (g k) ω - covariance H f (g k)) = _
    rw [projection_sum, hω, hc]
    change (∑ k, a k * (I (g k) ω - covariance H f (g k))) = _
    simp only [mul_sub, Finset.sum_sub_distrib])
  have hμ' : HasLaw (L ∘ (fun ω k ↦ I (g k) ω))
      (gaussianReal 0 (energy H h)) μ := hμ.congr (by
    filter_upwards [hi] with ω hω
    change L (fun k ↦ I (g k) ω) = _
    rw [projection_sum, hω])
  rw [hν'.map_eq, hμ'.map_eq]

/-- 02.20 / 03.19: measurable processes identified coordinatewise with
the corrected and original integrals have the same entire product law.
Finite-dimensional identification and projective uniqueness discharge the
uncountable index step without intersecting uncountably many null sets. -/
theorem integrals_tilt_identDistrib {T : Type*}
    (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    (f : J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ))))
    (g : T → J → Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) (H : ℝ))))
    {X Y : T → Ω → ℝ} (hmX : ∀ t, Measurable (X t)) (hmY : ∀ t, Measurable (Y t))
    (heX : ∀ t, X t =ᵐ[tilt μ (linearIntegral hB H f) (energy H f)]
      fun ω ↦ linearIntegral hB H (g t) ω - covariance H f (g t))
    (heY : ∀ t, Y t =ᵐ[μ] (linearIntegral hB H (g t) : Ω → ℝ)) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω)
      (tilt μ (linearIntegral hB H f) (energy H f)) μ := by
  have hf : HasLaw (linearIntegral hB H f) (gaussianReal 0 (energy H f)) μ := by
    simpa only [linearIntegral_eq] using integral_hasLaw hB H f
  let := tilt_isProbabilityMeasure hf
  have hx : AEMeasurable (fun ω t ↦ X t ω)
      (tilt μ (linearIntegral hB H f) (energy H f)) :=
    (Measurable.of_eval hmX).aemeasurable
  have hy : AEMeasurable (fun ω t ↦ Y t ω) μ :=
    (Measurable.of_eval hmY).aemeasurable
  refine ⟨hx, hy, ?_⟩
  have hp := isProjectiveLimit_map hx
  have he (S : Finset T) :
      (tilt μ (linearIntegral hB H f) (energy H f)).map
          (fun ω ↦ S.restrict (fun t ↦ X t ω)) =
        μ.map (fun ω ↦ S.restrict (fun t ↦ Y t ω)) := by
    have hxS : (fun ω ↦ S.restrict (fun t ↦ X t ω)) =ᵐ[
        tilt μ (linearIntegral hB H f) (energy H f)]
        fun ω (t : S) ↦ linearIntegral hB H (g t) ω - covariance H f (g t) := by
      filter_upwards [ae_all_iff.mpr fun t : S ↦ heX t] with ω hω
      exact funext hω
    have hyS : (fun ω ↦ S.restrict (fun t ↦ Y t ω)) =ᵐ[μ]
        fun ω (t : S) ↦ linearIntegral hB H (g t) ω := by
      filter_upwards [ae_all_iff.mpr fun t : S ↦ heY t] with ω hω
      exact funext hω
    rw [Measure.map_congr hxS, Measure.map_congr hyS]
    exact (finite_integrals_tilt_identDistrib hB H f (fun t : S ↦ g t)).map_eq
  simp_rw [he] at hp
  exact hp.unique (isProjectiveLimit_map hy)

end Joint
end
end MindFormal.DeterministicBrownianShift
