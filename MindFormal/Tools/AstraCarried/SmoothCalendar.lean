import MindFormal.Tools.AstraCarried.TraceBudget
import Mathlib.Analysis.Calculus.MeanValue

set_option linter.style.header false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- Continuous finite-energy replacement of one primitive display jump. -/
def smoothJump (κ a v t : ℝ) : ℝ := v * (1 - Real.exp (-κ * max (t - a) 0))

theorem smoothJump_lipschitz {κ : ℝ} (hκ : 0 ≤ κ) (a v : ℝ) :
    LipschitzWith ⟨|v| * κ, mul_nonneg (abs_nonneg _) hκ⟩ (smoothJump κ a v) := by
  have hex (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
      ‖Real.exp (-κ * w) - Real.exp (-κ * u)‖ ≤ κ * ‖w - u‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun z ↦ Real.exp (-κ * z) * (-κ))
      (s := Ici 0) _ _ (convex_Ici _) hu hw
    · intro z _
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id z).const_mul (-κ)).exp).hasDerivWithinAt (s := Ici 0)
    · intro z hz
      have he : Real.exp (-κ * z) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hz)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        abs_of_nonneg hκ]
      exact mul_le_of_le_one_left hκ he
  have ht : LipschitzWith 1 (fun t : ℝ ↦ t - a) :=
    lipschitzWith_iff_norm_sub_le.mpr (by intro s t; simp)
  have hm := ht.max_const 0
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro s t
  have he := hex (max (s - a) 0) (max (t - a) 0) (le_max_right _ _) (le_max_right _ _)
  have hb : ‖max (t - a) 0 - max (s - a) 0‖ ≤ ‖s - t‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, norm_sub_rev] using hm.dist_le_mul t s
  change ‖smoothJump κ a v s - smoothJump κ a v t‖ ≤ (|v| * κ) * ‖s - t‖
  rw [show smoothJump κ a v s - smoothJump κ a v t =
    v * (Real.exp (-κ * max (t - a) 0) - Real.exp (-κ * max (s - a) 0)) by
      unfold smoothJump; ring, norm_mul, Real.norm_eq_abs v]
  calc
    _ ≤ |v| * (κ * ‖max (t - a) 0 - max (s - a) 0‖) :=
      mul_le_mul_of_nonneg_left he (abs_nonneg _)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg v) hκ)]

theorem smoothJump_eq_expConv {κ a t : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (v : ℝ) : smoothJump κ a v t = expConv κ 0 (Page.stepJump a v) t := by
  rw [Page.expConv_stepJump hκ ha ht]
  by_cases h : a < t
  · simp [smoothJump, h, max_eq_left (sub_nonneg.mpr h.le)]
  · have hat : t - a ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
    simp [smoothJump, h, max_eq_right hat]

def smoothCalendar {K : Type*} [Fintype K] {N : ℕ}
    (κ : ℝ) (cut : K → ℝ) (jump : K → Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  ∑ k, smoothJump κ (cut k) (jump k i) t

theorem smoothCalendar_eq_expConv {K : Type*} [Fintype K] {N : ℕ} {κ t : ℝ}
    (hκ : 0 < κ) (ht : 0 ≤ t) (cut : K → ℝ) (jump : K → Fin N → ℝ)
    (hc : ∀ k, 0 ≤ cut k) (i : Fin N) :
    smoothCalendar κ cut jump t i =
      expConv κ 0 (fun s ↦ Page.stepSignal cut jump s i) t := by
  change (∑ k, smoothJump κ (cut k) (jump k i) t) =
    expConv κ 0 (fun s ↦ ∑ k, Page.stepJump (cut k) (jump k i) s) t
  rw [Page.expConv_steps]
  exact Finset.sum_congr rfl fun k _ ↦ smoothJump_eq_expConv hκ (hc k) ht _

theorem smoothCalendar_zero {K : Type*} [Fintype K] {N : ℕ}
    (κ : ℝ) (cut : K → ℝ) (jump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k) :
    smoothCalendar κ cut jump 0 = 0 := by
  ext i
  apply Finset.sum_eq_zero
  intro k _
  simp [smoothJump, max_eq_right (neg_nonpos.mpr (hc k))]

theorem smoothCalendar_lipschitz {K : Type*} [Fintype K] {N : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (cut : K → ℝ) (jump : K → Fin N → ℝ) (i : Fin N) :
    LipschitzWith ⟨κ * ∑ k, ‖jump k‖, by positivity⟩
      (fun t ↦ smoothCalendar κ cut jump t i) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro s t
  change ‖(∑ k, smoothJump κ (cut k) (jump k i) s) -
    ∑ k, smoothJump κ (cut k) (jump k i) t‖ ≤ (κ * ∑ k, ‖jump k‖) * ‖s - t‖
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k, ‖smoothJump κ (cut k) (jump k i) s -
        smoothJump κ (cut k) (jump k i) t‖ := norm_sum_le _ _
    _ ≤ ∑ k, (κ * ‖jump k‖) * ‖s - t‖ := by
      apply Finset.sum_le_sum
      intro k _
      have hh := (lipschitzWith_iff_norm_sub_le.mp
        (smoothJump_lipschitz hκ (cut k) (jump k i))) s t
      apply hh.trans
      change (|jump k i| * κ) * ‖s - t‖ ≤ (κ * ‖jump k‖) * ‖s - t‖
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hk : |jump k i| ≤ ‖jump k‖ := norm_le_pi_norm (jump k) i
      nlinarith [mul_le_mul_of_nonneg_left hk hκ]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem smoothCalendar_bounds {K : Type*} [Fintype K] {N : ℕ} {κ H X : ℝ}
    (hκ : 0 < κ) (hX : 0 ≤ X) (cut : K → ℝ) (jump : K → Fin N → ℝ)
    (hc : ∀ k, 0 ≤ cut k)
    (hb : ∀ t ∈ Icc 0 H, ∀ i, Page.stepSignal cut jump t i ∈ Icc 0 X)
    {t : ℝ} (ht : t ∈ Icc 0 H) (i : Fin N) :
    smoothCalendar κ cut jump t i ∈ Icc 0 X := by
  rw [smoothCalendar_eq_expConv hκ ht.1 cut jump hc i]
  simpa only [max_eq_right hX, mem_Icc] using expConv_bounds hκ ht.1 (le_refl (0 : ℝ))
    (Page.stepSignal_integrable cut jump i 0 t)
    (fun s hs ↦ (hb s ⟨hs.1, hs.2.trans ht.2⟩ i).1)
    (fun s hs ↦ (hb s ⟨hs.1, hs.2.trans ht.2⟩ i).2)

theorem expConv_congr_on {ν x₀ t : ℝ} (ht : 0 ≤ t) {f g : ℝ → ℝ}
    (he : EqOn f g (Icc 0 t)) : expConv ν x₀ f t = expConv ν x₀ g t := by
  unfold expConv
  congr 3
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  exact congrArg (fun z : ℝ ↦ Real.exp (ν * s) * z) (he hs)

/-- Both C3 bills concern the explicit continuous schedule used by the
native preparation, with every preceding jump and trace tail included. -/
theorem smoothCalendar_budgets {K : Type*} [Fintype K] {N : ℕ} {κ lam H : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hH : 0 ≤ H)
    (cut : K → ℝ) (jump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k) (i : Fin N) :
    (∫ t in (0 : ℝ)..H, |smoothCalendar κ cut jump t i -
      Page.stepSignal cut jump t i|) ≤ Page.jumpVariation cut jump H / κ ∧
    (∫ t in (0 : ℝ)..H,
      |expConv lam 0 (fun s ↦ smoothCalendar κ cut jump s i) t -
        Page.stepSignal cut jump t i|) ≤
      Page.jumpVariation cut jump H / κ + Page.jumpVariation cut jump H / lam := by
  have he : EqOn (fun t ↦ smoothCalendar κ cut jump t i)
      (expConv κ 0 (fun t ↦ Page.stepSignal cut jump t i)) (Ici 0) := by
    intro t ht
    exact smoothCalendar_eq_expConv hκ ht cut jump hc i
  have hx : (∫ t in (0 : ℝ)..H, |smoothCalendar κ cut jump t i -
      Page.stepSignal cut jump t i|) =
      ∫ t in (0 : ℝ)..H, |expConv κ 0 (fun s ↦ Page.stepSignal cut jump s i) t -
        Page.stepSignal cut jump t i| := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hH] at ht
    exact congrArg (fun z : ℝ ↦ |z - Page.stepSignal cut jump t i|) (he ht.1)
  have hr : (∫ t in (0 : ℝ)..H,
      |expConv lam 0 (fun s ↦ smoothCalendar κ cut jump s i) t -
        Page.stepSignal cut jump t i|) =
      ∫ t in (0 : ℝ)..H,
        |expConv lam 0 (expConv κ 0 (fun s ↦ Page.stepSignal cut jump s i)) t -
          Page.stepSignal cut jump t i| := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hH] at ht
    exact congrArg (fun z : ℝ ↦ |z - Page.stepSignal cut jump t i|)
      (expConv_congr_on (ν := lam) (x₀ := 0) ht.1
        (f := fun s ↦ smoothCalendar κ cut jump s i)
        (g := expConv κ 0 (fun s ↦ Page.stepSignal cut jump s i))
        (fun _ hs ↦ he hs.1))
  rw [hx, hr]
  exact double_filter_budget hκ hlam hH cut jump hc i

end
end MindFormal.AstraCarried
