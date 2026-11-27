import MindFormal.Tools.A881MovingReturn.ContractionLag
import MindFormal.Tools.CompanionBounds.ReflectedConvolution
set_option linter.style.header false

/-! Integral contraction comparison. A moving error bound is proved by
comparison of the two Volterra equations, not supplied as a tracking field. -/
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory

theorem lag_eq_expConv {a : ℝ} (ha : 0 < a) (δ d C t : ℝ) :
    lag a δ d C t = expConv a d (fun s => C / a * Real.exp (-δ * s)) t := by
  have hi : (∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s)) *
      (C / a * Real.exp (-δ * s))) = (C / a) * fadingKernel a δ t := by
    rw [fadingKernel, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [expConv_eq, hi, lag]
  field_simp

theorem lag_continuous {a : ℝ} (_ha : 0 < a) (δ d C : ℝ) :
    Continuous (lag a δ d C) := by
  by_cases he : a = δ
  · subst δ
    rw [show lag a a d C = (fun t => d * Real.exp (-a * t) +
      C * t * Real.exp (-a * t)) from funext (lag_resonant a d C)]
    fun_prop
  · rw [show lag a δ d C = (fun t => d * Real.exp (-a * t) +
      C * ((Real.exp (-δ * t) - Real.exp (-a * t)) / (a - δ))) from
      funext (lag_nonresonant he d C)]
    fun_prop

theorem lag_zero (a δ d C : ℝ) : lag a δ d C 0 = d := by simp [lag, fadingKernel]

theorem lag_reference {ν L : ℝ} (hν : 0 < ν) (hL : L < 1)
    (δ d F t : ℝ) (ht : 0 ≤ t) :
    lag (ν * (1 - L)) δ d (ν * F) t =
      expConv ν d (fun s => L * lag (ν * (1 - L)) δ d (ν * F) s +
        F * Real.exp (-δ * s)) t := by
  let a := ν * (1 - L)
  have ha : 0 < a := mul_pos hν (sub_pos.mpr hL)
  let B := lag a δ d (ν * F)
  have hid := expConv_integral (ν := a) (x₀ := d) ht
    ((by fun_prop : Continuous (fun s : ℝ => (ν * F) / a * Real.exp (-δ * s))).intervalIntegrable
      0 t)
  have heq (s : ℝ) (hs : s ∈ Icc 0 t) :
      B s = B 0 + (∫ u in (0 : ℝ)..s,
        ν * ((L * B u + F * Real.exp (-δ * u)) - B u)) + 0 := by
    have hh := hid.2 0 s le_rfl hs.1 hs.2
    simp_rw [← lag_eq_expConv ha] at hh
    dsimp [B]
    rw [lag_zero, add_zero]
    rw [← sub_eq_iff_eq_add']
    rw [lag_zero] at hh
    rw [hh]
    apply intervalIntegral.integral_congr
    intro u _
    field_simp
    dsimp [a]
    ring
  have hh := CompanionBounds.damped_convolution hν ht B (fun _ => 0)
    (fun s => L * B s + F * Real.exp (-δ * s)) (lag_continuous ha _ _ _).continuousOn
    continuous_const.continuousOn rfl
    ((((lag_continuous ha δ d (ν * F)).const_mul L).add
      (by fun_prop : Continuous (fun s : ℝ => F * Real.exp (-δ * s)))).intervalIntegrable _ _) heq
  simpa only [B, a, lag_zero, CompanionBounds.discountedVariation, mul_zero,
    intervalIntegral.integral_zero, sub_zero, add_zero] using hh

theorem expConv_add_constant {ν x t c : ℝ} (hν : 0 < ν) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    expConv ν x (fun s => f s + c) t = expConv ν x f t + c * (1 - Real.exp (-ν * t)) := by
  rw [expConv_eq, expConv_eq]
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (hf.continuousOn_mul (by fun_prop))
    ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-ν * (t - s)) * c)).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const]
  have hk := expKernel_integral hν t
  calc
    _ = Real.exp (-ν * t) * x + ν * (∫ s in (0 : ℝ)..t,
        Real.exp (-ν * (t - s)) * f s) +
        (ν * ∫ s in (0 : ℝ)..t, Real.exp (-ν * (t - s))) * c := by ring
    _ = _ := by rw [hk]; ring

theorem contractive_comparison {ν L d H : ℝ} (hν : 0 < ν)
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hH : 0 ≤ H)
    {φ B f : ℝ → ℝ} (hφ : Continuous φ) (hB : Continuous B) (hf : Continuous f)
    (hφeq : ∀ t ∈ Icc 0 H, φ t ≤ expConv ν d (fun s => L * φ s + f s) t)
    (hBeq : ∀ t ∈ Icc 0 H, B t = expConv ν d (fun s => L * B s + f s) t) :
    ∀ t ∈ Icc 0 H, φ t ≤ B t := by
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hH)
    (hφ.sub hB).continuousOn
  let M := φ τ - B τ
  have hbound (t) (ht : t ∈ Icc 0 H) : φ t - B t ≤ M := hmax ht
  by_cases hm : M ≤ 0
  · intro t ht
    linarith [hbound t ht]
  have hMp : 0 < M := lt_of_not_ge hm
  have hmono := expConv_mono (T := fun s => L * φ s + f s)
    (T' := fun s => L * B s + f s + L * M) hν hτ.1 (le_refl d)
    (((hφ.const_mul L).add hf).intervalIntegrable _ _)
    ((((hB.const_mul L).add hf).add continuous_const).intervalIntegrable _ _)
    (fun s hs => by
      have hh := mul_le_mul_of_nonneg_left (hbound s ⟨hs.1, hs.2.trans hτ.2⟩) hL0
      change L * φ s + f s ≤ L * B s + f s + L * M
      linarith)
  change expConv ν d (fun s => L * φ s + f s) τ ≤
    expConv ν d (fun s => (L * B s + f s) + L * M) τ at hmono
  rw [expConv_add_constant hν (f := fun s => L * B s + f s)
      (((hB.const_mul L).add hf).intervalIntegrable _ _),
    ← hBeq τ hτ] at hmono
  have hh := (hφeq τ hτ).trans hmono
  have he : 0 ≤ Real.exp (-ν * τ) := (Real.exp_pos _).le
  have hb : M ≤ L * M * (1 - Real.exp (-ν * τ)) := by dsimp [M]; linarith
  have hLM : L * M < M := by nlinarith
  have hp : 0 ≤ L * M * Real.exp (-ν * τ) := mul_nonneg (mul_nonneg hL0 hMp.le) he
  have : False := by nlinarith
  exact this.elim

theorem contractive_fading_bound {ν L d F δ H : ℝ} (hν : 0 < ν)
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hH : 0 ≤ H)
    {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hineq : ∀ t ∈ Icc 0 H, φ t ≤
      expConv ν d (fun s => L * φ s + F * Real.exp (-δ * s)) t) :
    ∀ t ∈ Icc 0 H, φ t ≤ lag (ν * (1 - L)) δ d (ν * F) t := by
  exact contractive_comparison hν hL0 hL1 hH hφ
    (lag_continuous (mul_pos hν (sub_pos.mpr hL1)) _ _ _) (by fun_prop)
    hineq (fun t ht => lag_reference hν hL1 _ _ _ _ ht.1)

theorem contractive_fading_bound_on {ν L d F δ H : ℝ} (hν : 0 < ν)
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hH : 0 ≤ H)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 H))
    (hineq : ∀ t ∈ Icc 0 H, φ t ≤
      expConv ν d (fun s => L * φ s + F * Real.exp (-δ * s)) t) :
    ∀ t ∈ Icc 0 H, φ t ≤ lag (ν * (1 - L)) δ d (ν * F) t := by
  let clip := fun t : ℝ => max 0 (min H t)
  let ψ := φ ∘ clip
  have hclip : Continuous clip := by fun_prop
  have hmap (t : ℝ) : clip t ∈ Icc 0 H :=
    ⟨le_max_left _ _, max_le hH (min_le_left _ _)⟩
  have heq (t : ℝ) (ht : t ∈ Icc 0 H) : ψ t = φ t := by
    dsimp [ψ, clip]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hc : Continuous ψ := hφ.comp_continuous hclip hmap
  have hh := contractive_fading_bound hν hL0 hL1 hH hc (fun t ht => by
    rw [heq t ht]
    have hi : expConv ν d (fun s => L * ψ s + F * Real.exp (-δ * s)) t =
        expConv ν d (fun s => L * φ s + F * Real.exp (-δ * s)) t := by
      unfold expConv
      congr 3
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      dsimp only
      rw [heq s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hi]
    exact hineq t ht)
  intro t ht
  simpa only [heq t ht] using hh t ht

end
end MindFormal.A881MovingReturn
