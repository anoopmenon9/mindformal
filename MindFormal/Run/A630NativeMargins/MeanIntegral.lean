import MindFormal.Run.A630NativeMargins.PushGeometry
import MindFormal.Tools.A630NativeMargins.Time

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

omit [Fintype J] in
theorem native_target_product_integrable (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Ω ↦ GivenCompleteHistory.target E.observed a z.1 z.2 i)
      ((timeMeasure.restrict (Ioc 0 H)).prod μ) := by
  let τ := timeMeasure.restrict (Ioc 0 H)
  let : IsFiniteMeasure τ :=
    inferInstanceAs (IsFiniteMeasure (MathFin.ItoIntegralCLM.timeMeasure_T H))
  apply Integrable.of_bound (native_target_joint E a i τ).aestronglyMeasurable
    (1 - (E.observed.member a).activity.g)
  apply Filter.Eventually.of_forall
  intro z
  have h := assembledTarget_bounds (E.observed.member a).drift
    (E.observed.input z.1 z.2 a) (E.observed.rawMode z.1 z.2 a)
      (E.observed.path a z.1 z.2) i
  change 0 ≤ GivenCompleteHistory.target E.observed a z.1 z.2 i ∧
    GivenCompleteHistory.target E.observed a z.1 z.2 i < 1 - (E.observed.member a).activity.g at h
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2.le

omit [Fintype J] in
theorem meanTarget_integrable (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    IntervalIntegrable (meanTarget E a i) volume 0 H :=
  GivenCompleteHistory.intervalIntegrable_of_time
    (native_target_product_integrable E a i H).integral_prod_left

omit [Fintype J] in
theorem meanActivity_zero (a : A) (i : Fin (N a)) {x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀) :
    meanActivity E a i 0 = x₀ := by
  simp only [meanActivity, Real.toNNReal_zero]
  rw [integral_congr_ae initial]
  simp

omit [Fintype J] in
theorem meanPush_zero (floor : FloorOnly E) (a : A) (i : Fin (N a)) :
    meanPush E a i 0 = 0 := by
  simp only [meanPush, Real.toNNReal_zero]
  rw [integral_congr_ae ((native_push_mono E floor a i).mono fun _ h ↦ h.2)]
  simp

theorem mean_writer (a : A) (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (t : ℝ≥0) (ht : t ≤ H) :
    (∫ ω, activityWriter E a i t ω ∂μ) = (E.observed.member a).activity.ν *
      (meanTarget E a i t - meanActivity E a i t) := by
  have hx := (native_activity_memLp E a i H initial bound t ht).integrable (by norm_num)
  have he := integral_sub (native_target_integrable E a i t) hx
  simp only [activityWriter, integral_const_mul, he, meanTarget, meanActivity,
    Real.toNNReal_coe]

/-- The mean equation holds at every prefix of the horizon. Its sole
centering input was proved from the bounded original loading. -/
theorem mean_integral_equation (a : A) (i : Fin (N a)) (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    meanActivity E a i t = x₀ +
      (∫ s in (0 : ℝ)..t, (E.observed.member a).activity.ν *
        (meanTarget E a i s - meanActivity E a i s)) + meanPush E a i t := by
  have htH : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hb : ∀ ω, ∀ s ∈ Ioc 0 t.toNNReal,
      ∑ j, activityLoading E a i (s, ω) j ^ 2 ≤ G ^ 2 :=
    fun ω s hs ↦ bound ω s ⟨hs.1, hs.2.trans htH⟩
  have he := native_mean_integral E a i t.toNNReal initial hb
  change meanActivity E a i t = x₀ + _ + meanPush E a i t at he
  rw [integral_time_eq] at he
  rw [Real.coe_toNNReal _ ht.1] at he
  rw [he]
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hsm := mean_writer E a i H initial bound s.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans ht.2))
  simpa only [Real.coe_toNNReal _ hs.1] using hsm

theorem meanPush_monotoneOn (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    MonotoneOn (meanPush E a i) (Icc 0 (H : ℝ)) := by
  intro s hs t ht hst
  apply integral_mono_ae
    (native_push_integrable E a i s.toNNReal initial
      (fun ω u hu ↦ bound ω u ⟨hu.1, hu.2.trans (Real.toNNReal_le_iff_le_coe.mpr hs.2)⟩))
    (native_push_integrable E a i t.toNNReal initial
      (fun ω u hu ↦ bound ω u ⟨hu.1, hu.2.trans (Real.toNNReal_le_iff_le_coe.mpr ht.2)⟩))
  filter_upwards [native_push_mono E floor a i] with ω hω
  exact hω.1 (Real.toNNReal_mono hst)

end
end MindFormal.A630NativeMargins
