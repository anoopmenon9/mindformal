import MindFormal.Run.A630NativeMargins.MeanIntegral

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A674GeneralNoise
open scoped NNReal Topology BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem discounted_push_product_integrable (floor : FloorOnly E) (a : A)
    (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (fun z : ℝ≥0 × Ω ↦ Real.exp (-(E.observed.member a).activity.ν *
      ((H : ℝ) - z.1)) * nativePush E a i z.1 z.2)
        ((timeMeasure.restrict (Ioc 0 H)).prod μ) := by
  let τ := timeMeasure.restrict (Ioc 0 H)
  let : IsFiniteMeasure τ :=
    inferInstanceAs (IsFiniteMeasure (MathFin.ItoIntegralCLM.timeMeasure_T H))
  apply ((native_push_integrable E a i H initial bound).comp_snd τ).mono'
  · exact (((by fun_prop : Measurable (fun z : ℝ≥0 × Ω ↦
      Real.exp (-(E.observed.member a).activity.ν * ((H : ℝ) - z.1)))).mul
        (native_push_joint E a i)).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae (native_push_mono E floor a i)] with z ht hk
  have h0 : 0 ≤ nativePush E a i z.1 z.2 := by
    have hh := hk.1 (show (0 : ℝ≥0) ≤ z.1 from bot_le)
    dsimp only at hh
    rwa [hk.2] at hh
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg h0]
  have hker : Real.exp (-(E.observed.member a).activity.ν * ((H : ℝ) - z.1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (E.observed.member a).activity.ν_pos.le) (sub_nonneg.mpr ht.2))
  exact (mul_le_of_le_one_left h0 hker).trans (hk.1 ht.2)

theorem discounted_push_integrable (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    Integrable (dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i)) μ := by
  let ν := (E.observed.member a).activity.ν
  have hi := (discounted_push_product_integrable E floor a i H initial bound).integral_prod_right
  have he (ω : Ω) : (∫ s in (0 : ℝ)..(H : ℝ),
      Real.exp (-ν*((H : ℝ)-s))*nativePush E a i s.toNNReal ω) =
      ∫ s in Ioc 0 H, Real.exp (-ν*((H : ℝ)-s))*nativePush E a i s ω ∂timeMeasure := by
    rw [integral_time_eq]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le H.coe_nonneg] at hs
    dsimp only
    rw [Real.coe_toNNReal _ hs.1]
  unfold dampedInnovation
  change Integrable (fun ω ↦ nativePush E a i H ω - ν *
    (∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-ν*((H : ℝ)-s))*nativePush E a i s.toNNReal ω)) μ
  simp_rw [he]
  exact (native_push_integrable E a i H initial bound).sub (hi.const_mul ν)

theorem discounted_push_fubini (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    (∫ ω, dampedInnovation (E.observed.member a).activity.ν H
      (nativePush E a i) ω ∂μ) = meanPush E a i H -
        (E.observed.member a).activity.ν * ∫ s in (0 : ℝ)..(H : ℝ),
          Real.exp (-(E.observed.member a).activity.ν * ((H : ℝ) - s)) * meanPush E a i s := by
  let ν := (E.observed.member a).activity.ν
  let f := fun z : ℝ≥0 × Ω ↦ Real.exp (-ν * ((H : ℝ) - z.1)) * nativePush E a i z.1 z.2
  have hf : Integrable f ((timeMeasure.restrict (Ioc 0 H)).prod μ) :=
    discounted_push_product_integrable E floor a i H initial bound
  have hi : Integrable (fun ω ↦ ∫ s in Ioc 0 H, f (s, ω) ∂timeMeasure) μ :=
    hf.swap.integral_prod_left
  have he (ω : Ω) : (∫ s in (0 : ℝ)..(H : ℝ),
      Real.exp (-ν * ((H : ℝ) - s)) * nativePush E a i s.toNNReal ω) =
      ∫ s in Ioc 0 H, f (s, ω) ∂timeMeasure := by
    rw [integral_time_eq]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le H.coe_nonneg] at hs
    simp only [f, Real.coe_toNNReal _ hs.1]
  have hs := integral_sub (native_push_integrable E a i H initial bound) (hi.const_mul ν)
  unfold dampedInnovation
  change (∫ ω, nativePush E a i H ω - ν * (∫ s in (0 : ℝ)..(H : ℝ),
    Real.exp (-ν * ((H : ℝ) - s)) * nativePush E a i s.toNNReal ω) ∂μ) = _
  simp_rw [he]
  have hfs : Integrable (Function.uncurry (fun ω s ↦ f (s, ω)))
      (μ.prod (timeMeasure.restrict (Ioc 0 H))) := hf.swap
  rw [hs, integral_const_mul, integral_integral_swap hfs]
  simp only [f, integral_const_mul]
  have hconv : (∫ s in Ioc 0 H, Real.exp (-ν * ((H : ℝ) - s)) *
      (∫ ω, nativePush E a i s ω ∂μ) ∂timeMeasure) =
      ∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-ν * ((H : ℝ) - s)) * meanPush E a i s := by
    rw [integral_time_eq]
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [uIcc_of_le H.coe_nonneg] at hs'
    simp only [meanPush, Real.coe_toNNReal _ hs'.1]
  rw [hconv]
  simp only [meanPush, Real.toNNReal_coe]
  rfl

end
end MindFormal.A630NativeMargins
