import MindFormal.Chapters.Ch02.A630NativeMargins.MeanMeasure
import MindFormal.Run.A630NativeMargins.PushFubini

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

theorem whole_mean_iff_cumulative (_floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (referenceTarget : ℝ → ℝ) (hr : IntervalIntegrable referenceTarget volume 0 H) :
    (∀ t ∈ Icc (0 : ℝ) H, meanActivity E a i t =
      expConv (E.observed.member a).activity.ν x₀ referenceTarget t) ↔
    ∀ t ∈ Icc (0 : ℝ) H, (∫ s in (0 : ℝ)..t, (E.observed.member a).activity.ν *
      (meanTarget E a i s - referenceTarget s)) + meanPush E a i t = 0 := by
  let ν := (E.observed.member a).activity.ν
  let x := meanActivity E a i
  let k := meanPush E a i
  let r := expConv ν x₀ referenceTarget
  have hx := meanActivity_continuousOn E a i H initial bound
  have hxi := hx.intervalIntegrable_of_Icc (μ := volume) H.coe_nonneg
  have hTi := meanTarget_integrable E a i H
  have hsub {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) : uIcc 0 t ⊆ uIcc 0 (H : ℝ) := by
    rw [uIcc_of_le ht.1, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc_right ht.2
  have hsplit (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      (∫ s in (0 : ℝ)..t, ν * (meanTarget E a i s - x s)) =
      (∫ s in (0 : ℝ)..t, ν * (referenceTarget s - x s)) +
      (∫ s in (0 : ℝ)..t, ν * (meanTarget E a i s - referenceTarget s)) := by
    rw [← intervalIntegral.integral_add
      (((hr.sub hxi).const_mul ν).mono_set (hsub ht))
      (((hTi.sub hr).const_mul ν).mono_set (hsub ht))]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have href (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
      r t = x₀ + ∫ s in (0 : ℝ)..t, ν * (referenceTarget s - r s) := by
    have he := (expConv_integral (ν := ν) (x₀ := x₀) H.coe_nonneg hr).2
      0 t le_rfl ht.1 ht.2
    simpa only [expConv_zero, sub_eq_iff_eq_add, add_comm] using he
  constructor
  · intro he t ht
    have hc := mean_integral_equation E a i H initial bound t ht
    change x t = x₀ + _ + k t at hc
    rw [hsplit t ht] at hc
    have hix : (∫ s in (0 : ℝ)..t, ν * (referenceTarget s - x s)) =
        ∫ s in (0 : ℝ)..t, ν * (referenceTarget s - r s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      dsimp only
      rw [show x s = r s from he s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hix] at hc
    have hxt : x t = r t := he t ht
    have hh := href t ht
    change (∫ s in (0 : ℝ)..t, ν * (meanTarget E a i s - referenceTarget s)) + k t = 0
    linarith
  · intro he t ht
    have hEq (s : ℝ) (hs : s ∈ Icc 0 t) :
        x s = x 0 + (∫ w in (0 : ℝ)..s, ν * (referenceTarget w - x w)) + (0 : ℝ) := by
      have hsH : s ∈ Icc 0 (H : ℝ) := ⟨hs.1, hs.2.trans ht.2⟩
      have hc := mean_integral_equation E a i H initial bound s hsH
      change x s = x₀ + _ + k s at hc
      rw [hsplit s hsH] at hc
      have hb := he s hsH
      have h0 : x 0 = x₀ := meanActivity_zero E a i initial
      rw [h0]
      change (∫ w in (0 : ℝ)..s, ν * (meanTarget E a i w - referenceTarget w)) + k s = 0 at hb
      linarith
    have hc := rp_damped_convolution (E.observed.member a).activity.ν_pos ht.1
      x (fun _ ↦ 0) referenceTarget (hx.mono (Icc_subset_Icc_right ht.2))
      continuousOn_const rfl (hr.mono_set (hsub ht)) hEq
    rw [show x 0 = x₀ from meanActivity_zero E a i initial] at hc
    simpa only [rpDecayingVariation, mul_zero, intervalIntegral.integral_zero,
      sub_self, add_zero] using hc

/-- RP3's whole-interval equivalence for a complete native run with its
minimal physical zero-floor regulator. A fixed initial activity and a
finite global bound on the original activity loading derive centering
and all required moments. For any integrable deterministic reference
target, the mean gap vanishes at every time exactly when the literal
signed measure nu*(mean target-reference target)dt+d(mean push),
restricted to the closed working interval, is zero. Endpoint equality
alone is not the criterion. Supplied proof steps: none. -/
@[clause "02.20" 7]
theorem result_02_20_7_whole_iff_L636 (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (referenceTarget : ℝ → ℝ) (hr : IntervalIntegrable referenceTarget volume 0 H) :
    (∀ t ∈ Icc (0 : ℝ) H, meanActivity E a i t -
      expConv (E.observed.member a).activity.ν x₀ referenceTarget t = 0) ↔
    (signedMeanBalance E floor a i H initial bound referenceTarget).restrict (Icc 0 H) = 0 := by
  rw [restricted_signed_zero_iff H.coe_nonneg]
  simp only [sub_eq_zero]
  rw [whole_mean_iff_cumulative E floor a i H initial bound referenceTarget hr]
  constructor <;> intro he t ht
  · rw [signedMeanBalance_cumulative E floor a i H initial bound referenceTarget hr ht]
    exact he t ht
  · rw [← signedMeanBalance_cumulative E floor a i H initial bound referenceTarget hr ht]
    exact he t ht

/-- RP3 with actual Fubini assembly of the physical weighted push. Under
the complete native run, fixed initial information and finite global
original loading bound, its expectation is the Stieltjes convolution
with the mean push. The comparison target is deterministic and
integrable. Neither a mean-zero innovation nor an integrability or
expected-push conclusion is assumed. Supplied proof steps: none. -/
@[clause "02.20" 7]
theorem result_02_20_7_fubini_L636 (floor : FloorOnly E) (a : A) (i : Fin (N a))
    (H : ℝ≥0) {G x₀ : ℝ}
    (initial : ∀ᵐ ω ∂μ, nativeActivity E a i 0 ω = x₀)
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t, ω) j ^ 2 ≤ G ^ 2)
    (referenceTarget : ℝ → ℝ) (hr : IntervalIntegrable referenceTarget volume 0 H) :
    meanActivity E a i H - expConv (E.observed.member a).activity.ν x₀ referenceTarget H =
      (E.observed.member a).activity.ν *
        (∫ s in (0 : ℝ)..(H : ℝ), Real.exp (-(E.observed.member a).activity.ν *
          ((H : ℝ) - s)) * (meanTarget E a i s - referenceTarget s)) +
        ∫ ω, dampedInnovation (E.observed.member a).activity.ν H (nativePush E a i) ω ∂μ := by
  rw [discounted_push_fubini E floor a i H initial bound]
  exact (result_02_20_7_centered_L636 E floor a i H initial bound referenceTarget hr).1

end
end MindFormal.A630NativeMargins
