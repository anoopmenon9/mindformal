import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option linter.style.header false

/-! The calculus of a best gap.

For a function `F` of the gap with derivative `J` at every positive gap: a positive gap is a
global best over an allowed set exactly when `J` integrates to at most zero from it to every
allowed gap (`best_iff_integral`), so a best positive gap exists exactly when some positive gap
obeys that condition (`exists_best_iff`); at an interior best gap `J = 0` (`deriv_zero_of_best`);
`J = 0` with a negative derivative of `J` gives a strict local maximum (`strict_max`). On a
differentiable branch `ℓ*(d)` of zeros of `J(ℓ, d)`, where `J` has partial derivatives near the
point continuous at it and `∂_ℓ J ≠ 0`, the branch moves at `-∂_d J / ∂_ℓ J`, and with `∂_ℓ J < 0`
it grows, holds or shrinks exactly as `∂_d J` is positive, zero or negative (`branch_rate`). -/

namespace MindFormal.A784CutWellPosed.Spacing
noncomputable section
open Set Filter Topology MeasureTheory

/-- **The best-gap condition.** -/
theorem best_iff_integral {F J : ℝ → ℝ} (hF : ∀ z, 0 < z → HasDerivAt F (J z) z)
    {𝒜 : Set ℝ} (h𝒜 : 𝒜 ⊆ Ioi 0) {ℓs : ℝ} (hℓs : 0 < ℓs)
    (hJ : ∀ ℓ ∈ 𝒜, IntervalIntegrable J volume ℓs ℓ) :
    (∀ ℓ ∈ 𝒜, F ℓ ≤ F ℓs) ↔ ∀ ℓ ∈ 𝒜, ∫ z in ℓs..ℓ, J z ≤ 0 := by
  have hint : ∀ ℓ ∈ 𝒜, ∫ z in ℓs..ℓ, J z = F ℓ - F ℓs := by
    intro ℓ hℓ
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz ↦ hF z ?_) (hJ ℓ hℓ)
    have hℓ0 : 0 < ℓ := h𝒜 hℓ
    rcases le_total ℓs ℓ with h | h
    · rw [uIcc_of_le h] at hz; exact hℓs.trans_le hz.1
    · rw [uIcc_of_ge h] at hz; exact hℓ0.trans_le hz.1
  constructor
  · intro h ℓ hℓ; rw [hint ℓ hℓ]; linarith [h ℓ hℓ]
  · intro h ℓ hℓ; have := h ℓ hℓ; rw [hint ℓ hℓ] at this; linarith

/-- A best positive gap exists exactly when some positive gap obeys the integral condition. -/
theorem exists_best_iff {F J : ℝ → ℝ} (hF : ∀ z, 0 < z → HasDerivAt F (J z) z)
    {𝒜 : Set ℝ} (h𝒜 : 𝒜 ⊆ Ioi 0)
    (hJ : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, IntervalIntegrable J volume a b) :
    (∃ ℓs ∈ 𝒜, ∀ ℓ ∈ 𝒜, F ℓ ≤ F ℓs) ↔ ∃ ℓs ∈ 𝒜, ∀ ℓ ∈ 𝒜, ∫ z in ℓs..ℓ, J z ≤ 0 :=
  ⟨fun ⟨ℓs, hs, h⟩ ↦ ⟨ℓs, hs, (best_iff_integral hF h𝒜 (h𝒜 hs) (hJ ℓs hs)).mp h⟩,
    fun ⟨ℓs, hs, h⟩ ↦ ⟨ℓs, hs, (best_iff_integral hF h𝒜 (h𝒜 hs) (hJ ℓs hs)).mpr h⟩⟩

/-- At an interior best gap, where `F` is differentiable, `J = 0`. -/
theorem deriv_zero_of_best {F : ℝ → ℝ} {j ℓs : ℝ} {𝒜 : Set ℝ} (hint : 𝒜 ∈ 𝓝 ℓs)
    (hbest : ∀ ℓ ∈ 𝒜, F ℓ ≤ F ℓs) (hF : HasDerivAt F j ℓs) : j = 0 :=
  IsLocalMax.hasDerivAt_eq_zero (Filter.mem_of_superset hint fun ℓ hℓ ↦ hbest ℓ hℓ) hF

/-- **A negative derivative of `J` at a zero of `J` gives a strict local maximum.** -/
theorem strict_max {F J : ℝ → ℝ} {ℓs j : ℝ} (hF : ∀ᶠ z in 𝓝 ℓs, HasDerivAt F (J z) z)
    (hJ0 : J ℓs = 0) (hJ : HasDerivAt J j ℓs) (hj : j < 0) :
    ∃ δ > 0, ∀ ℓ, 0 < |ℓ - ℓs| → |ℓ - ℓs| < δ → F ℓ < F ℓs := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hJ
  have hjj : 0 < -j / 2 := by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ((hJ hjj).and hF)
  refine ⟨δ, hδ, fun ℓ hℓ0 hℓδ ↦ ?_⟩
  have hin : ∀ z, |z - ℓs| < δ → (|J z - J ℓs - (z - ℓs) • j| ≤ -j / 2 * ‖z - ℓs‖ ∧
      HasDerivAt F (J z) z) := fun z hz ↦
    hball (by simpa [Metric.mem_ball, Real.dist_eq] using hz)
  -- the sign of `J` near the zero
  have hpos : ∀ z, |z - ℓs| < δ → z < ℓs → 0 < J z := by
    intro z hz hzs
    have h := (hin z hz).1
    rw [hJ0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h
    have habs : |z - ℓs| = ℓs - z := by rw [abs_of_neg (by linarith)]; ring
    rw [habs] at h
    have := (abs_le.mp h).1
    nlinarith
  have hneg : ∀ z, |z - ℓs| < δ → ℓs < z → J z < 0 := by
    intro z hz hzs
    have h := (hin z hz).1
    rw [hJ0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h
    have habs : |z - ℓs| = z - ℓs := abs_of_pos (by linarith)
    rw [habs] at h
    have := (abs_le.mp h).2
    nlinarith
  rcases lt_or_gt_of_ne (abs_pos.mp hℓ0) with hlt | hgt
  · -- left of the zero: `F` increases up to it
    have hsub : Icc ℓ ℓs ⊆ {z | |z - ℓs| < δ} := fun z hz ↦ by
      have : |z - ℓs| ≤ |ℓ - ℓs| := by
        rw [abs_of_nonpos (by linarith [hz.2]), abs_of_neg hlt]; linarith [hz.1]
      exact this.trans_lt hℓδ
    have hmono : StrictMonoOn F (Icc ℓ ℓs) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (HasDerivAt.continuousOn fun z hz ↦ (hin z (hsub hz)).2)
        (fun z hz ↦ by
          rw [interior_Icc] at hz
          rw [(hin z (hsub (Ioo_subset_Icc_self hz))).2.deriv]
          exact hpos z (hsub (Ioo_subset_Icc_self hz)) hz.2)
    exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  · -- right of the zero: `F` decreases from it
    have hsub : Icc ℓs ℓ ⊆ {z | |z - ℓs| < δ} := fun z hz ↦ by
      have : |z - ℓs| ≤ |ℓ - ℓs| := by
        rw [abs_of_nonneg (by linarith [hz.1]), abs_of_pos hgt]; linarith [hz.2]
      exact this.trans_lt hℓδ
    have hanti : StrictAntiOn F (Icc ℓs ℓ) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (HasDerivAt.continuousOn fun z hz ↦ (hin z (hsub hz)).2)
        (fun z hz ↦ by
          rw [interior_Icc] at hz
          rw [(hin z (hsub (Ioo_subset_Icc_self hz))).2.deriv]
          exact hneg z (hsub (Ioo_subset_Icc_self hz)) hz.1)
    exact hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)

/-- **The motion of a best gap.** -/
theorem branch_rate {G G₁ G₂ : ℝ → ℝ → ℝ} {ℓb : ℝ → ℝ} {d₀ r : ℝ}
    (h₁ : ∀ᶠ v in 𝓝 (ℓb d₀, d₀), HasDerivAt (fun x ↦ G x v.2) (G₁ v.1 v.2) v.1)
    (h₂ : ∀ᶠ v in 𝓝 (ℓb d₀, d₀), HasDerivAt (fun y ↦ G v.1 y) (G₂ v.1 v.2) v.2)
    (c₁ : ContinuousAt (fun v : ℝ × ℝ ↦ G₁ v.1 v.2) (ℓb d₀, d₀))
    (c₂ : ContinuousAt (fun v : ℝ × ℝ ↦ G₂ v.1 v.2) (ℓb d₀, d₀))
    (hb : HasDerivAt ℓb r d₀) (hz : ∀ᶠ d in 𝓝 d₀, G (ℓb d) d = 0)
    (hne : G₁ (ℓb d₀) d₀ ≠ 0) :
    r = -G₂ (ℓb d₀) d₀ / G₁ (ℓb d₀) d₀ ∧
      (G₁ (ℓb d₀) d₀ < 0 → ((0 < r ↔ 0 < G₂ (ℓb d₀) d₀) ∧ (r = 0 ↔ G₂ (ℓb d₀) d₀ = 0) ∧
        (r < 0 ↔ G₂ (ℓb d₀) d₀ < 0))) := by
  let L₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G₁ x y)
  let L₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun x y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G₂ x y)
  have hs := hasStrictFDerivAt_uncurry_coprod (f := G) (f₁ := L₁) (f₂ := L₂) (u := (ℓb d₀, d₀))
    (h₁.mono fun v hv ↦ hv.hasFDerivAt) (h₂.mono fun v hv ↦ hv.hasFDerivAt)
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp c₁)
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp c₂)
  have hγ : HasDerivAt (fun d ↦ (ℓb d, d)) (r, 1) d₀ := hb.prodMk (hasDerivAt_id d₀)
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun d ↦ (ℓb d, d)) d₀ hs.hasFDerivAt hγ
  have h0 : HasDerivAt (fun d ↦ Function.uncurry G (ℓb d, d)) 0 d₀ :=
    (hasDerivAt_const d₀ (0 : ℝ)).congr_of_eventuallyEq (hz.mono fun d hd ↦ by simpa using hd)
  have heq0 := hc.unique h0
  have heq : r * G₁ (ℓb d₀) d₀ + 1 * G₂ (ℓb d₀) d₀ = 0 := heq0
  have hr : r = -G₂ (ℓb d₀) d₀ / G₁ (ℓb d₀) d₀ := by
    field_simp
    linarith
  refine ⟨hr, fun hneg ↦ ?_⟩
  rw [hr]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hc'; push Not at hc'
    have : -G₂ (ℓb d₀) d₀ / G₁ (ℓb d₀) d₀ ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
    linarith
  · exact div_pos_of_neg_of_neg (by linarith) hneg
  · rw [div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · exact absurd h hne
  · rw [h, neg_zero, zero_div]
  · by_contra hc'; push Not at hc'
    have : 0 ≤ -G₂ (ℓb d₀) d₀ / G₁ (ℓb d₀) d₀ :=
      div_nonneg_of_nonpos (by linarith) hneg.le
    linarith
  · exact div_neg_of_pos_of_neg (by linarith) hneg

end
end MindFormal.A784CutWellPosed.Spacing
