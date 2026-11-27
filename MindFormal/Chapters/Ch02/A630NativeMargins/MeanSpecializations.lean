import MindFormal.Chapters.Ch02.A630NativeMargins.MeanEquivalence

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

/-- Zero mean accumulated physical push is equivalent to no push on the
whole interval, by monotonicity and positivity, without future conditioning. -/
theorem meanPush_zero_iff_no_push (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2) :
    (∀ t ∈ Icc (0 : ℝ) H, meanPush E a i t = 0) ↔
      ∀ᵐ ω ∂μ, ∀ t ≤ H, nativePush E a i t ω = 0 := by
  have hk := native_push_mono E floor a i
  constructor
  · intro he
    have hn : 0 ≤ᵐ[μ] nativePush E a i H := hk.mono fun ω hh ↦ by
      have hs := hh.1 (show (0 : ℝ≥0) ≤ H from bot_le)
      dsimp only at hs
      rwa [hh.2] at hs
    have hz : (∫ ω, nativePush E a i H ω ∂μ) = 0 := by
      simpa only [meanPush, Real.toNNReal_coe] using he H ⟨H.coe_nonneg, le_rfl⟩
    have hae := (integral_eq_zero_iff_of_nonneg_ae hn
      (native_push_integrable E a i H initial bound)).mp hz
    filter_upwards [hk, hae] with ω hm he t ht
    have h1 := hm.1 (show (0 : ℝ≥0) ≤ t from bot_le)
    have h2 := hm.1 ht
    dsimp only at h1 h2
    rw [hm.2] at h1
    rw [he] at h2
    exact le_antisymm h2 h1
  · intro he t ht
    have htt : t.toNNReal ≤ H := Real.toNNReal_le_iff_le_coe.mpr ht.2
    change (∫ ω, nativePush E a i t.toNNReal ω ∂μ) = 0
    have hze : nativePush E a i t.toNNReal =ᵐ[μ] fun _ ↦ 0 :=
      he.mono fun _ h ↦ h _ htt
    rw [integral_congr_ae hze, integral_zero]

/-- RP3's fixed-target specialization. The actual target equals its
deterministic integrable reference almost surely at each time. Fixed
initial information and the finite global original loading bound derive
centering, while FloorOnly identifies the minimal physical regulator.
The mean gap is nonnegative throughout; equality of the whole mean path
holds exactly when the actual floor push is zero almost surely on the
whole interval. No future-contact conditioning is introduced.
Supplied proof steps: none. -/
@[clause "02.20" 7]
theorem result_02_20_7_fixed_target_L636 (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (referenceTarget : ℝ → ℝ) (hr : IntervalIntegrable referenceTarget volume 0 H)
    (fixed : ∀ t ∈ Icc (0 : ℝ) H, ∀ᵐ ω ∂μ,
      GivenCompleteHistory.target E.observed a t.toNNReal ω i = referenceTarget t) :
    (∀ t ∈ Icc (0 : ℝ) H, 0 ≤ meanActivity E a i t -
      expConv (E.observed.member a).activity.ν x₀ referenceTarget t) ∧
    ((∀ t ∈ Icc (0 : ℝ) H, meanActivity E a i t =
      expConv (E.observed.member a).activity.ν x₀ referenceTarget t) ↔
      ∀ᵐ ω ∂μ, ∀ t ≤ H, nativePush E a i t ω = 0) := by
  have hm (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) : meanTarget E a i t = referenceTarget t := by
    change (∫ ω, GivenCompleteHistory.target E.observed a t.toNNReal ω i ∂μ) = _
    rw [integral_congr_ae (fixed t ht), integral_const, probReal_univ, one_smul]
  have hi (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      (∫ s in (0 : ℝ)..t, (E.observed.member a).activity.ν *
        (meanTarget E a i s-referenceTarget s)) = 0 := by
    calc
      _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        dsimp only
        rw [hm s ⟨hs.1, hs.2.trans ht.2⟩, sub_self, mul_zero]
      _ = 0 := intervalIntegral.integral_zero
  constructor
  · intro t ht
    let τ : ℝ≥0 := ⟨t, ht.1⟩
    have hb : ∀ ω, ∀ s ∈ Ioc 0 τ, ∑ j, activityLoading E a i (s,ω) j^2 ≤ G^2 :=
      fun ω s hs ↦ bound ω s ⟨hs.1, hs.2.trans ht.2⟩
    have hrt : IntervalIntegrable referenceTarget volume 0 t := hr.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc_right ht.2)
    have hc := (result_02_20_7_centered_L636 E floor a i τ initial hb referenceTarget hrt).1
    have hz : (∫ s in (0 : ℝ)..t, Real.exp (-(E.observed.member a).activity.ν*(t-s))*
        (meanTarget E a i s-referenceTarget s)) = 0 := by
      calc
        _ = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le ht.1] at hs
          dsimp only
          rw [hm s ⟨hs.1,hs.2.trans ht.2⟩,sub_self,mul_zero]
        _ = 0 := intervalIntegral.integral_zero
    change meanActivity E a i t - expConv (E.observed.member a).activity.ν x₀ referenceTarget t =
      (E.observed.member a).activity.ν * (∫ s in (0 : ℝ)..t,
        Real.exp (-(E.observed.member a).activity.ν*(t-s))*
          (meanTarget E a i s-referenceTarget s)) +
        rpDecayingVariation (E.observed.member a).activity.ν (meanPush E a i) t at hc
    rw [hz, mul_zero, zero_add] at hc
    rw [hc]
    exact (rp_push_contribution (E.observed.member a).activity.ν_pos ht.1
      (meanPush E a i) (meanPush_continuousOn E floor a i τ initial hb)
      (meanPush_zero E floor a i) (meanPush_monotoneOn E floor a i τ initial hb)).2.1
  · rw [whole_mean_iff_cumulative E floor a i H initial bound referenceTarget hr]
    have hi' : (∀ t ∈ Icc (0 : ℝ) H, (∫ s in (0 : ℝ)..t,
        (E.observed.member a).activity.ν * (meanTarget E a i s-referenceTarget s)) +
        meanPush E a i t = 0) ↔ ∀ t ∈ Icc (0 : ℝ) H, meanPush E a i t = 0 := by
      constructor <;> intro he t ht
      · simpa only [hi t ht, zero_add] using he t ht
      · simpa only [hi t ht, zero_add] using he t ht
    rw [hi']
    exact meanPush_zero_iff_no_push E floor a i H initial bound

end
end MindFormal.A630NativeMargins
