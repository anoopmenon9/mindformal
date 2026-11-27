import MindFormal.Chapters.Ch02.A630NativeMargins.TransformedPush
import MindFormal.Chapters.Ch02.A630NativeMargins.MeanEquivalence
import MindFormal.Run.A630NativeMargins.TargetDiscrepancy

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A674GeneralNoise
open scoped NNReal Topology BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- The actual minimal zero-floor push is integrable. Its transformed
expectation is nonnegative and bounded by twice the exact exponential
innovation scale. The global loading bound supplies both moments and
unstopping; no mean-zero or regulator-mean conclusion is a premise. -/
theorem native_floor_mean_bound (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ} (hG : 0 ≤ G)
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    let F := dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i)
    Integrable F μ ∧ 0 ≤ ∫ ω, F ω ∂μ ∧
      (∫ ω, F ω ∂μ) ≤ 2 * ReflectedOU.chi (E.observed.member a).activity.ν G H := by
  intro F
  have hi := discounted_push_integrable E floor a i H initial bound
  have hb := native_discounted_push_bound E floor a i H bound
  have hm := discounted_excursion_memLp (activityWindow E a i H)
    (activityWindow_covers E a i H) (E.observed.member a).activity.ν_pos bound
  refine ⟨hi,integral_nonneg_of_ae (hb.mono fun _ h ↦ h.1),?_⟩
  exact (integral_mono_ae hi (hm.1.integrable (by norm_num))
    (hb.mono fun _ h ↦ h.2)).trans
      (discounted_excursion_mean (activityWindow E a i H)
        (activityWindow_covers E a i H) (E.observed.member a).activity.ν_pos hG bound)

/-- RP4 for the complete native experiment, with fixed initial information,
finite global original activity-loading bound and the ordinary physical
zero-floor regulator. The deterministic comparison target is integrable
and lies in the printed target range. Both the discrepancy allowance and
the Doob factor two are derived; input, learning and focus may change the
actual target. Supplied proof steps: none. -/
@[clause "02.20" 8]
theorem result_02_20_8_RP4_L636 (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ} (hG : 0 ≤ G)
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (r : ℝ → ℝ) (hr : IntervalIntegrable r volume 0 H)
    (hR : ∀ s ∈ Icc (0 : ℝ) H, 0 ≤ r s ∧ r s ≤ 1 - (E.observed.member a).activity.g) :
    -targetAllowance E a i r H ≤
      meanActivity E a i H - expConv (E.observed.member a).activity.ν x₀ r H ∧
    meanActivity E a i H - expConv (E.observed.member a).activity.ν x₀ r H ≤
      targetAllowance E a i r H + 2 * ReflectedOU.chi (E.observed.member a).activity.ν G H ∧
    targetAllowance E a i r H ≤ (1 - (E.observed.member a).activity.g) *
      (1-Real.exp (-(E.observed.member a).activity.ν*H)) := by
  have hid := result_02_20_7_fubini_L636 E floor a i H initial bound r hr
  have hf := native_floor_mean_bound E floor a i H hG initial bound
  have ht := target_allowance_bounds E a i H r hr hR
  have ha := abs_le.mp ht.1
  exact ⟨by linarith [hf.2.1],by linarith [hf.2.2],ht.2⟩

end
end MindFormal.A630NativeMargins
