/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Tools.PathwiseContinuation
import MindFormal.Tools.IntegralRestart

/-! Preparation enclosures allow every paid jump of a nonnegative reference. -/

namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory

variable {K : Type*} [Fintype K]

theorem reflection_arbitrary_reference {H D : ℝ} (mask : K → Bool)
    (f : C(HorizonTime H, K → ℝ)) (r : HorizonTime H → K → ℝ)
    (hD : 0 ≤ D) (t : HorizonTime H)
    (hr : ∀ s i, mask i = true → 0 ≤ r s i)
    (hfr : ∀ s, s ≤ t → ‖f s - r s‖ ≤ D) :
    ‖productReflection mask f t - r t‖ ≤ 2 * D := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * D)).mpr
  intro i
  have hb (s : HorizonTime H) (hs : s ≤ t) : |f s i - r s i| ≤ D :=
    (norm_le_pi_norm (f s - r s) i).trans (hfr s hs)
  cases hi : mask i
  · have he := (productReflection_coordinates mask f t i).2 hi
    change |productReflection mask f t i - r t i| ≤ _
    rw [he]
    exact (hb t le_rfl).trans (by linarith)
  · have hk0 := (floorReflection_nonnegative (pathCoordinate f i) t).1
    have hk : floorRegulator (pathCoordinate f i) t ≤ D := by
      apply floorRegulator_le _ _ hD
      intro s hs
      have hh := (abs_le.mp (hb s hs)).1
      change -(f s i) ≤ D
      linarith [hr s i hi]
    change |productReflection mask f t i - r t i| ≤ _
    simp only [productReflection, ContinuousMap.pi_eval, hi, ite_true]
    change |f t i + floorRegulator (pathCoordinate f i) t - r t i| ≤ _
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (hb t le_rfl)).1],
      by linarith [(abs_le.mp (hb t le_rfl)).2]⟩

/-- Two-Lipschitz reflection and Grönwall with a paid, possibly discontinuous
reference residual. Only the driving-path difference is put into the
continuous running norm. No continuity of the jumping reference is assumed. -/
theorem residual_enclosure {H ε b J L : ℝ} (hH : 0 ≤ H)
    (mask : K → Bool) (f fref : ℝ → K → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hfref : IntervalIntegrable fref volume 0 H)
    (s sref : K → ℝ) (w x : C(HorizonTime H, K → ℝ))
    (r : HorizonTime H → K → ℝ) (hε : 0 ≤ ε) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hx : reflectedForcing hH mask f hf s w = x)
    (hr : ∀ t i, mask i = true → 0 ≤ r t i)
    (hres : ∀ t, ‖r t - (sref + ∫ u in (0 : ℝ)..(t : ℝ), fref u)‖ ≤ J)
    (hstart : ‖s - sref‖ ≤ ε) (hw : ∀ t, ‖w t‖ ≤ b)
    (hwriter : ∀ t : HorizonTime H, ‖f t - fref t‖ ≤ L * ‖x t - r t‖) :
    ∀ t, ‖x t - r t‖ ≤ 2 * (ε + b + J) * Real.exp (2 * L * H) := by
  let a := forcingInput hH f hf s w
  let aRef := forcingInput hH fref hfref sref 0
  let d := a - aRef
  let R := runningPathNorm d
  let D : ℝ → ℝ := fun t ↦ J + R.IccExtend hH t
  have hDc : Continuous D := continuous_const.add (R.IccExtend hH).continuous
  have hDe (t : HorizonTime H) : D t = J + R t := by
    dsimp only [D]
    rw [show R.IccExtend hH t = R t from Set.IccExtend_val hH R t]
  have hDn : ∀ t ∈ Icc 0 H, 0 ≤ D t := by
    intro t ht
    rw [hDe ⟨t, ht⟩]
    exact add_nonneg hJ (runningPathNorm_ge d _ _ le_rfl).1
  have hstate (t : HorizonTime H) : ‖x t - r t‖ ≤ 2 * D t := by
    rw [hDe]
    rw [← hx]
    apply reflection_arbitrary_reference mask a r
      (add_nonneg hJ (runningPathNorm_ge d t t le_rfl).1) t hr
    intro u hut
    have hnr := norm_sub_le_norm_sub_add_norm_sub (a u) (aRef u) (r u)
    have hh := hres u
    have href : aRef u = sref + ∫ v in (0 : ℝ)..(u : ℝ), fref v := by
      simp [aRef, forcingInput, horizonPrimitive]
      rfl
    rw [← href] at hh
    rw [norm_sub_rev] at hh
    have hd := (runningPathNorm_ge d u t hut).2
    change ‖a u - aRef u‖ ≤ R t at hd
    linarith
  have hDineq (t : HorizonTime H) :
      D t ≤ ε + b + J + (2 * L) * ∫ u in (0 : ℝ)..(t : ℝ), D u := by
    have hInt : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), D u :=
      intervalIntegral.integral_nonneg t.property.1 fun u hu ↦
        hDn u ⟨hu.1, hu.2.trans t.property.2⟩
    have hR : R t ≤ ε + b + (2 * L) * ∫ u in (0 : ℝ)..(t : ℝ), D u := by
      apply runningPathNorm_le d t (by positivity)
      intro u hut
      have hi : ‖∫ v in (0 : ℝ)..(u : ℝ), (f v - fref v)‖ ≤
          (2 * L) * ∫ v in (0 : ℝ)..(t : ℝ), D v := by
        have hii := (hf.sub hfref).mono_set (by
          rw [uIcc_of_le u.property.1, uIcc_of_le hH]
          exact Icc_subset_Icc le_rfl u.property.2)
        calc
          _ ≤ ∫ v in (0 : ℝ)..(u : ℝ), (2 * L) * D v := by
            apply (intervalIntegral.norm_integral_le_integral_norm u.property.1).trans
            apply intervalIntegral.integral_mono_on u.property.1 hii.norm
              ((continuous_const.mul hDc).intervalIntegrable _ _)
            intro v hv
            let vH : HorizonTime H := ⟨v, hv.1, hv.2.trans u.property.2⟩
            have hh := (hwriter vH).trans (mul_le_mul_of_nonneg_left (hstate vH) hL)
            simp only [Pi.mul_apply] at hh ⊢
            convert hh using 1
            ring
          _ = (2 * L) * ∫ v in (0 : ℝ)..(u : ℝ), D v :=
            intervalIntegral.integral_const_mul _ _
          _ ≤ _ := by
            gcongr
            apply intervalIntegral.integral_mono_interval le_rfl u.property.1 hut
              ?_ (hDc.intervalIntegrable _ _)
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
            exact hDn v ⟨hv.1.le, hv.2.trans t.property.2⟩
      have hfU := hf.mono_set (by
        rw [uIcc_of_le u.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl u.property.2)
      have hrU := hfref.mono_set (by
        rw [uIcc_of_le u.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl u.property.2)
      have he : d u = (s - sref) + (∫ v in (0 : ℝ)..(u : ℝ), (f v - fref v)) + w u := by
        change (s + (∫ v in (0 : ℝ)..(u : ℝ), f v) + w u) -
          (sref + (∫ v in (0 : ℝ)..(u : ℝ), fref v) + 0) = _
        rw [intervalIntegral.integral_sub hfU hrU]
        abel
      rw [he]
      exact (norm_add_le _ _).trans
        ((add_le_add (norm_add_le _ _) le_rfl).trans
          (by linarith [hstart, hw u]))
    rw [hDe]
    linarith
  have hG := pathwise_integral_gronwall (H := H) (K := 2 * L) (A := ε + b + J)
    (add_nonneg (add_nonneg hε hb) hJ) (by positivity) D hDc hDn (by
      intro t ht
      exact hDineq ⟨t, ht⟩)
  intro t
  apply (hstate t).trans
  have hd := hG t t.property
  have he : Real.exp (2 * L * (t : ℝ)) ≤ Real.exp (2 * L * H) := by gcongr; exact t.property.2
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hε hb) hJ) (sub_nonneg.mpr he)]

/-- The same paid-jump estimate is local in time. Only the noise and
Lipschitz bounds up to the selected endpoint are used, as required before
an artificial box exit. -/
theorem residual_enclosure_prefix {H ε b J L : ℝ} (hH : 0 ≤ H)
    (mask : K → Bool) (f fref : ℝ → K → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hfref : IntervalIntegrable fref volume 0 H)
    (s sref : K → ℝ) (w x : C(HorizonTime H, K → ℝ))
    (r : HorizonTime H → K → ℝ) (hε : 0 ≤ ε) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hx : reflectedForcing hH mask f hf s w = x)
    (hr : ∀ t i, mask i = true → 0 ≤ r t i)
    (hres : ∀ t, ‖r t - (sref + ∫ u in (0 : ℝ)..(t : ℝ), fref u)‖ ≤ J)
    (hstart : ‖s - sref‖ ≤ ε) (T : HorizonTime H)
    (hw : ∀ t, t ≤ T → ‖w t‖ ≤ b)
    (hwriter : ∀ t : HorizonTime H, t ≤ T → ‖f t - fref t‖ ≤ L * ‖x t - r t‖) :
    ‖x T - r T‖ ≤ 2 * (ε + b + J) * Real.exp (2 * L * H) := by
  have he := residual_enclosure T.property.1 mask f fref
    (forcing_prefix_integrable hH T f hf) (forcing_prefix_integrable hH T fref hfref)
    s sref (prefixPath T w) (prefixPath T x) (fun t ↦ r (prefixTime T t))
    hε hb hJ hL ((reflectedForcing_prefix hH T mask f hf s w).trans
      (congrArg (prefixPath T) hx))
    (fun t i hi ↦ hr (prefixTime T t) i hi) (fun t ↦ hres (prefixTime T t))
    hstart (fun t ↦ hw (prefixTime T t) t.property.2)
    (fun t ↦ hwriter (prefixTime T t) t.property.2) ⟨T, T.property.1, le_rfl⟩
  change ‖x T - r T‖ ≤ 2 * (ε + b + J) * Real.exp (2 * L * (T : ℝ)) at he
  apply he.trans
  gcongr
  exact T.property.2

end
end MindFormal.A716RecallConsumers
