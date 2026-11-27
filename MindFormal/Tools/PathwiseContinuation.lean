import MindFormal.Tools.TimeReflectedContinuation
import Mathlib.Algebra.Order.Star.Real
set_option linter.style.header false

/-!
02.12: bounds along a reflected integral path and continuation by cutoffs.
Only continuous additive drivers are used; the stochastic application is
restricted to constant amplitudes. Time-dependent forcing is integrated in the
ordinary Bochner sense. No global growth of assembled products is presumed.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

/-- 02.12: a start plus ordinary integrated forcing and continuous driver. -/
def forcingInput {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H)
    (f : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  ContinuousMap.const _ start + horizonPrimitive hH f hf + w

/-- 02.12: reflection of a start, integrable forcing and continuous additive
path. Separating forcing from state permits estimates along a solution. -/
def reflectedForcing {H : ℝ} {I : Type*} [Fintype I] (hH : 0 ≤ H)
    (reflect : I → Bool) (f : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, I → ℝ) :=
  productReflection reflect (forcingInput hH f hf start w)

/-- 02.12, constant-amplitude pathwise bound. For H>=0, finite coordinates,
any floor mask/start, integrable forcing f and continuous paths w,x, suppose
x is the reflection of start+integral(f)+w. If C>=0 and only along this path
norm(f(t))<=C*(1+norm(x(t))), then every x(t) has norm at most
2*(norm(start)+norm(w)+C*H)*exp(2*C*H). No global drift growth, differentiable
driver, probabilistic estimate or bound on the solution is assumed. -/
theorem reflectedForcing_growth_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) {C : ℝ} (hC : 0 ≤ C)
    (start : I → ℝ) (w x : C(HorizonTime H, I → ℝ))
    (hg : ∀ t : HorizonTime H, ‖f t‖ ≤ C * (1 + ‖x t‖))
    (hx : reflectedForcing hH reflect f hf start w = x) :
    ∀ t, ‖x t‖ ≤ 2 * (‖start‖ + ‖w‖ + C * H) * Real.exp (2 * C * H) := by
  let E := runningPathNorm x
  let D : ℝ → ℝ := E.IccExtend hH
  have hDc : Continuous D := (E.IccExtend hH).continuous
  have hDe (t : HorizonTime H) : D t = E t := Set.IccExtend_val hH E t
  have hDn : ∀ s ∈ Icc 0 H, 0 ≤ D s := by
    intro s hs
    rw [show D s = E ⟨s, hs⟩ from hDe ⟨s, hs⟩]
    exact (runningPathNorm_ge x _ _ le_rfl).1
  have hib (r : HorizonTime H) :
      IntervalIntegrable (fun s ↦ f s) volume 0 r :=
    hf.mono_set (by
      rw [uIcc_of_le r.property.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl r.property.2)
  have hE (t : HorizonTime H) : E t ≤ 2 * (‖start‖ + ‖w‖ + C * H) +
      (2 * C) * ∫ s in (0 : ℝ)..(t : ℝ), D s := by
    have hplus : ∀ s ∈ Icc 0 (t : ℝ), 0 ≤ 1 + D s := by
      intro s hs
      linarith [hDn s ⟨hs.1, hs.2.trans t.property.2⟩]
    have hip : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), 1 + D s :=
      intervalIntegral.integral_nonneg t.property.1 hplus
    have hfree (r : HorizonTime H) (hr : r ≤ t) :
        ‖forcingInput hH f hf start w r‖ ≤
          ‖start‖ + ‖w‖ + C * ∫ s in (0 : ℝ)..(t : ℝ), 1 + D s := by
      have hint : ‖∫ s in (0 : ℝ)..(r : ℝ), f s‖ ≤
          C * ∫ s in (0 : ℝ)..(t : ℝ), 1 + D s := by
        calc
          _ ≤ ∫ s in (0 : ℝ)..(r : ℝ), C * (1 + D s) := by
            apply (intervalIntegral.norm_integral_le_integral_norm r.property.1).trans
            apply intervalIntegral.integral_mono_on r.property.1 (hib r).norm
              ((continuous_const.mul (continuous_const.add hDc)).intervalIntegrable _ _)
            intro s hs
            let s' : HorizonTime H := ⟨s, hs.1, hs.2.trans r.property.2⟩
            change ‖f s‖ ≤ C * (1 + D s)
            rw [hDe s']
            exact (hg s').trans (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (runningPathNorm_ge x s' s' le_rfl).2) hC)
          _ = C * ∫ s in (0 : ℝ)..(r : ℝ), 1 + D s :=
            intervalIntegral.integral_const_mul _ _
          _ ≤ C * ∫ s in (0 : ℝ)..(t : ℝ), 1 + D s := by
            gcongr
            apply intervalIntegral.integral_mono_interval le_rfl r.property.1 hr
              ?_ ((continuous_const.add hDc).intervalIntegrable _ _)
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact hplus s ⟨hs.1.le, hs.2⟩
      change ‖start + (∫ s in (0 : ℝ)..(r : ℝ), f s) + w r‖ ≤ _
      calc
        _ ≤ ‖start + (∫ s in (0 : ℝ)..(r : ℝ), f s)‖ + ‖w r‖ :=
          norm_add_le _ _
        _ ≤ (‖start‖ + ‖∫ s in (0 : ℝ)..(r : ℝ), f s‖) + ‖w r‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := by linarith [w.norm_coe_le_norm r]
    have he : E t ≤ 2 * (‖start‖ + ‖w‖ +
        C * ∫ s in (0 : ℝ)..(t : ℝ), 1 + D s) := by
      apply runningPathNorm_le x t (by positivity)
      intro s hs
      have hb := productReflection_error reflect (forcingInput hH f hf start w) 0 s
        (by positivity : 0 ≤ ‖start‖ + ‖w‖ +
          C * ∫ u in (0 : ℝ)..(t : ℝ), 1 + D u)
        (fun r hrs ↦ by simpa using hfree r (hrs.trans hs))
      rw [productReflection_zero] at hb
      change ‖reflectedForcing hH reflect f hf start w s - 0‖ ≤ _ at hb
      simpa only [hx, sub_zero] using hb
    have heint : (∫ s in (0 : ℝ)..(t : ℝ), 1 + D s) =
        (t : ℝ) + ∫ s in (0 : ℝ)..(t : ℝ), D s := by
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hDc.intervalIntegrable _ _)]
      simp
    rw [heint] at he
    nlinarith [t.property.2]
  have hG := pathwise_integral_gronwall (H := H)
    (by positivity : 0 ≤ 2 * (‖start‖ + ‖w‖ + C * H))
    (by positivity : 0 ≤ 2 * C) D hDc hDn (by
      intro t ht
      simpa only [hDe ⟨t, ht⟩] using hE ⟨t, ht⟩)
  intro t
  have hb := hG t t.property
  rw [hDe] at hb
  apply ((runningPathNorm_ge x t t le_rfl).2.trans hb).trans
  gcongr
  exact t.property.2

/-- 02.12: read any finite family of state coordinates as a continuous path. -/
def projectPath {H : ℝ} {I J : Type*} (p : J → I)
    (x : C(HorizonTime H, I → ℝ)) : C(HorizonTime H, J → ℝ) :=
  ⟨fun t j ↦ x t (p j), by fun_prop⟩

/-- 02.12: the continuous linear coordinate projection used to commute
ordinary integrals with the activity/trace/learned coordinate reads. -/
def coordinateProjection {I J : Type*} [Fintype I] [Fintype J]
    (p : J → I) : (I → ℝ) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi (fun j ↦ ContinuousLinearMap.proj (p j))

/-- 02.12, constant-amplitude projection step. For any coordinate map p
and floor mask, projecting a continuous reflected input equals reflecting
the projected input with the projected mask. No injectivity is required. -/
theorem productReflection_project {H : ℝ} {I J : Type*} (p : J → I)
    (reflect : I → Bool) (x : C(HorizonTime H, I → ℝ)) :
    projectPath p (productReflection reflect x) =
      productReflection (reflect ∘ p) (projectPath p x) := by
  rfl

/-- 02.12, constant-amplitude projection step. For finite coordinate types,
every coordinate projection of interval-integrable forcing is integrable;
this uses an ordinary continuous linear map, not a stochastic integral. -/
theorem forcing_project_integrable {I J : Type*} [Fintype I] [Fintype J]
    (p : J → I) {f : ℝ → I → ℝ} {H : ℝ}
    (hf : IntervalIntegrable f volume 0 H) :
    IntervalIntegrable (fun t j ↦ f t (p j)) volume 0 H := by
  exact ⟨(coordinateProjection p).integrable_comp hf.1,
    (coordinateProjection p).integrable_comp hf.2⟩

/-- 02.12, constant-amplitude projection step. On H>=0 with finite
coordinates, projection of a reflected start+forcing-integral+driver is the
same reflected integral path in the selected coordinates. The forcing is
interval integrable and the additive driver continuous; no solution or growth
bound is assumed. This permits activity and trace estimates before learning. -/
theorem reflectedForcing_project {H : ℝ} {I J : Type*} [Fintype I] [Fintype J]
    (hH : 0 ≤ H) (p : J → I) (reflect : I → Bool)
    (f : ℝ → I → ℝ) (hf : IntervalIntegrable f volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H, I → ℝ)) :
    projectPath p (reflectedForcing hH reflect f hf start w) =
      reflectedForcing hH (reflect ∘ p) (fun t j ↦ f t (p j))
        (forcing_project_integrable p hf) (start ∘ p) (projectPath p w) := by
  rw [reflectedForcing, productReflection_project]
  apply congrArg (productReflection (reflect ∘ p))
  apply ContinuousMap.ext
  intro t
  have ht : IntervalIntegrable f volume 0 (t : ℝ) := hf.mono_set (by
    rw [uIcc_of_le t.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2)
  have he := (coordinateProjection p).intervalIntegral_comp_comm ht
  change (∫ s in (0 : ℝ)..(t : ℝ), fun j ↦ f s (p j)) =
    (fun j ↦ (∫ s in (0 : ℝ)..(t : ℝ), f s) (p j)) at he
  change (fun j ↦ start (p j) + (∫ s in (0 : ℝ)..(t : ℝ), f s) (p j) + w t (p j)) =
    fun j ↦ start (p j) + (∫ s in (0 : ℝ)..(t : ℝ), fun j ↦ f s (p j)) j + w t (p j)
  rw [he]

/-- 02.12, constant-amplitude cutoff estimate. For finite coordinates, a
nonnegative cutoff radius, any state and any coordinate projection, clamping
cannot increase the projected state's maximum norm. This preserves each
stage's growth estimate independently of the learned-coordinate cutoff. -/
theorem vectorClamp_project_norm {I J : Type*} [Fintype J]
    (p : J → I) {R : ℝ} (hR : 0 ≤ R) (z : I → ℝ) :
    ‖fun j ↦ vectorClamp R hR z (p j)‖ ≤ ‖fun j ↦ z (p j)‖ := by
  exact vectorClamp_norm hR (fun j ↦ z (p j))

end
end MindFormal
