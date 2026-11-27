import MindFormal.Tools.A595Carried.CommonQuadratic

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem coercive_injective (L : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hL : ∀ z, c*‖z‖^2 ≤ inner ℝ z (L z)) : Function.Injective L := by
  intro x y hxy
  have hz : L (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  have hh := hL (x-y)
  rw [hz,inner_zero_right] at hh
  have hs : ‖x-y‖^2 ≤ 0 := by
    by_contra hn
    exact (not_lt_of_ge hh) (mul_pos hc (lt_of_not_ge hn))
  have he : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

theorem coercive_unique_center [FiniteDimensional ℝ E] (L : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hL : ∀ z, c*‖z‖^2 ≤ inner ℝ z (L z)) (d : E) : ∃! center, L center = d := by
  have hi := coercive_injective L hc hL
  obtain ⟨center,he⟩ := LinearMap.surjective_of_injective (f := L.toLinearMap) hi d
  exact ⟨center,he,fun y hy ↦ hi (hy.trans he.symm)⟩

def affineFlow (L : E →L[ℝ] E) (center start : E) (t : ℝ) : E :=
  center+(NormedSpace.exp (t • (-L))) (start-center)

theorem affineFlow_initial (L : E →L[ℝ] E) (center start : E) :
    affineFlow L center start 0 = start := by
  simp [affineFlow]

theorem affineFlow_derivative [CompleteSpace E] (L : E →L[ℝ] E) (center start d : E)
    (he : L center = d) (t : ℝ) :
    HasDerivAt (affineFlow L center start) (d-L (affineFlow L center start t)) t := by
  have hd := (hasDerivAt_exp_smul_const' (-L) t).clm_apply
    (hasDerivAt_const t (start-center))
  convert hd.const_add center using 1
  · rfl
  · simp [affineFlow,← he]

def euclideanDistance (center x : E) : ℝ := (1/2)*‖x-center‖^2

theorem affine_distance_derivative (L : E →L[ℝ] E) (center d : E) (he : L center = d)
    {x : ℝ → E} {t : ℝ} (hx : HasDerivAt x (d-L (x t)) t) :
    HasDerivAt (fun s ↦ euclideanDistance center (x s))
      (-inner ℝ (x t-center) (L (x t-center))) t := by
  have hd := quadraticDistance_hasDerivAt (ContinuousLinearMap.id ℝ E)
    (fun _ _ ↦ rfl) center hx
  rw [← he,show L center-L (x t) = -(L (x t-center)) by simp,inner_neg_right] at hd
  simpa only [quadraticDistance,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,
    euclideanDistance] using hd

/-- A nonsymmetric coercive affine writer contracts at an explicit rate.
The comparison solution is supplied by its differential equation, not by
assuming its convergence or a decreasing distance. -/
theorem affine_distance_bound (L : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hL : ∀ z, c*‖z‖^2 ≤ inner ℝ z (L z))
    (center d : E) (he : L center = d) (x : ℝ → E)
    (hx : ∀ t, HasDerivAt x (d-L (x t)) t) :
    (∀ t, HasDerivAt (fun s ↦ euclideanDistance center (x s))
      (-inner ℝ (x t-center) (L (x t-center))) t) ∧
    Antitone (fun t ↦ euclideanDistance center (x t)) ∧
    (∀ t, 0 ≤ t → euclideanDistance center (x t) ≤
      Real.exp (-2*c*t)*euclideanDistance center (x 0)) := by
  have hd t := affine_distance_derivative L center d he (hx t)
  have hdec t : -inner ℝ (x t-center) (L (x t-center)) ≤
      -2*c*euclideanDistance center (x t) := by
    dsimp [euclideanDistance]
    linarith [hL (x t-center)]
  refine ⟨hd,antitone_of_hasDerivAt_nonpos hd (fun t ↦ ?_),?_⟩
  · exact neg_nonpos.mpr ((mul_nonneg hc.le (sq_nonneg _)).trans (hL _))
  have hw t := (((hasDerivAt_id t).const_mul (2*c)).exp).mul (hd t)
  have ham : Antitone (fun t ↦ Real.exp (2*c*t)*euclideanDistance center (x t)) := by
    apply antitone_of_hasDerivAt_nonpos hw
    intro t
    dsimp only [Pi.zero_apply,id_eq,mul_one]
    have hp := Real.exp_pos (2*c*t)
    nlinarith [mul_le_mul_of_nonneg_left (hdec t) hp.le]
  intro t ht
  have hh := ham ht
  simp only [mul_zero,Real.exp_zero,one_mul] at hh
  have hp := mul_le_mul_of_nonneg_left hh (Real.exp_pos (-2*c*t)).le
  have hex : Real.exp (-2*c*t)*Real.exp (2*c*t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  simpa only [← mul_assoc,hex,one_mul] using hp

theorem affine_converges (L : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hL : ∀ z, c*‖z‖^2 ≤ inner ℝ z (L z))
    (center d : E) (he : L center = d) (x : ℝ → E)
    (hx : ∀ t, HasDerivAt x (d-L (x t)) t) : Tendsto x atTop (𝓝 center) := by
  have hb := (affine_distance_bound L hc hL center d he x hx).2.2
  have hex : Tendsto (fun t : ℝ ↦ Real.exp (-2*c*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith : -2*c < 0))
  have hV : Tendsto (fun t ↦ euclideanDistance center (x t)) atTop (𝓝 0) := by
    apply squeeze_zero'
      (Eventually.of_forall fun t ↦ by dsimp [euclideanDistance]; positivity)
      (eventually_atTop.2 ⟨0,fun t ht ↦ hb t ht⟩)
    simpa only [zero_mul] using hex.mul_const (euclideanDistance center (x 0))
  have hsq : Tendsto (fun t ↦ ‖x t-center‖^2) atTop (𝓝 0) := by
    convert hV.const_mul 2 using 1
    · funext t
      dsimp [euclideanDistance]
      ring
    · simp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using hs

end
end MindFormal.A595Carried
