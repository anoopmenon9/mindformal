import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue.Direct
noncomputable section
open Set MeasureTheory
open scoped Topology

/-- The evaluated fading comparison, before multiplying by eta and F_i. -/
def fadingScalar (lam chi : ℝ) (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (chi * Real.exp (-2 * lam * t)) *
    ∫ s in (0 : ℝ)..t, Real.exp (-lam*s-chi*Real.exp (-2*lam*s)) * K s

theorem fadingScalar_zero (lam chi : ℝ) (K : ℝ → ℝ) : fadingScalar lam chi K 0 = 0 := by
  simp [fadingScalar]

theorem fadingScalar_ac {H lam chi : ℝ} {K : ℝ → ℝ}
    (hK : IntervalIntegrable K volume 0 H) :
    AbsolutelyContinuousOnInterval (fadingScalar lam chi K) 0 H := by
  have he : AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ Real.exp (chi * Real.exp (-2*lam*t))) 0 H := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  exact he.fun_mul ((hK.continuousOn_mul (by fun_prop)).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) left_mem_uIcc)

/-- The displayed integral itself solves the comparison equation, also
for merely integrable primary schedules. No comparison trajectory is supplied. -/
theorem fadingScalar_integral {H lam chi : ℝ} {K : ℝ → ℝ}
    (hH : 0 ≤ H) (hK : IntervalIntegrable K volume 0 H) :
    ∀ t ∈ Icc 0 H, fadingScalar lam chi K t =
      ∫ s in (0 : ℝ)..t, Real.exp (-lam*s)*K s -
        (2*lam*chi*Real.exp (-2*lam*s))*fadingScalar lam chi K s := by
  intro t ht
  have hKt : IntervalIntegrable K volume 0 t := hK.mono_set (by
    rw [uIcc_of_le hH, uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2)
  have hac := fadingScalar_ac (lam := lam) (chi := chi) hKt
  have hk : IntervalIntegrable
      (fun s ↦ Real.exp (-lam*s-chi*Real.exp (-2*lam*s))*K s) volume 0 t :=
    hKt.continuousOn_mul (by fun_prop)
  have hd : ∀ᵐ s, s ∈ uIoc (0 : ℝ) t → deriv (fadingScalar lam chi K) s =
      Real.exp (-lam*s)*K s -
        (2*lam*chi*Real.exp (-2*lam*s))*fadingScalar lam chi K s := by
    filter_upwards [hk.ae_hasDerivAt_integral] with s hs hst
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (chi*Real.exp (-2*lam*u)))
        (Real.exp (chi*Real.exp (-2*lam*s)) *
          (chi * (Real.exp (-2*lam*s) * (-2*lam)))) s := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id s).const_mul (-2*lam)).exp.const_mul chi).exp
    have h2 := h1.mul (hs (uIoc_subset_uIcc hst) 0 left_mem_uIcc)
    change HasDerivAt (fadingScalar lam chi K) _ s at h2
    rw [h2.deriv]
    have he : Real.exp (chi*Real.exp (-2*lam*s)) *
        Real.exp (-lam*s-chi*Real.exp (-2*lam*s)) = Real.exp (-lam*s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [fadingScalar]
    linear_combination (K s) * he
  have hft := hac.integral_deriv_eq_sub
  rw [fadingScalar_zero, sub_zero] at hft
  rw [← hft]
  exact intervalIntegral.integral_congr_ae hd

/-- Positivity of the integrating-factor kernel bounds the actual
reference integral by Kmax*t; no stability property is assumed. -/
theorem fadingScalar_bound {H lam chi Kmax : ℝ} {K : ℝ → ℝ}
    (hH : 0 ≤ H) (hlam : 0 ≤ lam) (hchi : 0 ≤ chi) (hmax : 0 ≤ Kmax)
    (hK : IntervalIntegrable K volume 0 H)
    (hbound : ∀ t ∈ Icc 0 H, |K t| ≤ Kmax) {t : ℝ} (ht : t ∈ Icc 0 H) :
    |fadingScalar lam chi K t| ≤ Kmax*H := by
  have hi := hK.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl ht.2)
  rw [fadingScalar, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  have hn : ‖∫ s in (0 : ℝ)..t, Real.exp (chi*Real.exp (-2*lam*t)) *
      (Real.exp (-lam*s-chi*Real.exp (-2*lam*s))*K s)‖ ≤ Kmax*|t-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    have he : Real.exp (chi*Real.exp (-2*lam*t)) *
        Real.exp (-lam*s-chi*Real.exp (-2*lam*s)) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hm : Real.exp (-2*lam*t) ≤ Real.exp (-2*lam*s) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2])
      nlinarith [mul_nonneg hlam hs.1.le, mul_le_mul_of_nonneg_left hm hchi]
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he (abs_nonneg (K s))).trans
      (by simpa using hbound s ⟨hs.1.le, hs.2.trans ht.2⟩)
  simp only [sub_zero, abs_of_nonneg ht.1] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left ht.2 hmax)

/-- A constant continuation outside the certified interval gives a
continuous real-time representative of the explicit finite reference. -/
def fadingExtension {H : ℝ} (hH : 0 ≤ H) (lam chi : ℝ) (K : ℝ → ℝ)
    (hK : IntervalIntegrable K volume 0 H) : C(ℝ, ℝ) :=
  (⟨fun t : Icc 0 H ↦ fadingScalar lam chi K t,
    continuousOn_iff_continuous_domRestrict.mp (by
      simpa only [uIcc_of_le hH] using (fadingScalar_ac (lam := lam) (chi := chi) hK).continuousOn)⟩ :
      C(Icc 0 H, ℝ)).IccExtend hH

theorem fadingExtension_on {H : ℝ} (hH : 0 ≤ H) (lam chi : ℝ) (K : ℝ → ℝ)
    (hK : IntervalIntegrable K volume 0 H) {t : ℝ} (ht : t ∈ Icc 0 H) :
    fadingExtension hH lam chi K hK t = fadingScalar lam chi K t := by
  change Set.IccExtend hH (fun s : Icc 0 H ↦ fadingScalar lam chi K s) t = _
  exact Set.IccExtend_val hH _ ⟨t, ht⟩

variable {I : Type*} [Fintype I]

def fadingBank {H : ℝ} (hH : 0 ≤ H) (lam chi eta : ℝ) (F : I → ℝ) (K : ℝ → ℝ)
    (hK : IntervalIntegrable K volume 0 H) (t : ℝ) (i : I) : ℝ :=
  eta * F i * fadingExtension hH lam chi K hK t

omit [Fintype I] in
theorem fadingBank_continuous {H : ℝ} (hH : 0 ≤ H) (lam chi eta : ℝ) (F : I → ℝ)
    (K : ℝ → ℝ) (hK : IntervalIntegrable K volume 0 H) :
    Continuous (fadingBank hH lam chi eta F K hK) :=
  continuous_pi fun i ↦ (fadingExtension hH lam chi K hK).continuous.const_mul (eta*F i)

theorem fadingBank_integral {H lam chi eta a : ℝ} (hH : 0 ≤ H) (F : I → ℝ)
    (K : ℝ → ℝ) (hK : IntervalIntegrable K volume 0 H)
    (hchi : 2 * lam * chi = eta * a * ∑ j, F j ^ 2) :
    ∀ t ∈ Icc 0 H, fadingBank hH lam chi eta F K hK t =
      ∫ s in (0 : ℝ)..t, fun i ↦ eta * (F i * Real.exp (-lam*s)) *
        (K s + ∑ j, (-a*(F j*Real.exp (-lam*s))) * fadingBank hH lam chi eta F K hK s j) := by
  intro t ht
  let g : ℝ → I → ℝ := fun s i ↦ eta * (F i * Real.exp (-lam*s)) *
    (K s + ∑ j, (-a*(F j*Real.exp (-lam*s))) * fadingBank hH lam chi eta F K hK s j)
  have hgi (i : I) : IntervalIntegrable (fun s ↦ g s i) volume 0 t := by
    have hcont : Continuous (fun s ↦ ∑ j, (-a*(F j*Real.exp (-lam*s))) *
        fadingBank hH lam chi eta F K hK s j) := by
      apply continuous_finsetSum
      intro j _
      exact (show Continuous (fun s : ℝ ↦ -a*(F j*Real.exp (-lam*s))) by fun_prop).mul
        ((continuous_apply j).comp (fadingBank_continuous hH lam chi eta F K hK))
    have hk := hK.mono_set (show uIcc (0 : ℝ) t ⊆ uIcc 0 H by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]; exact Icc_subset_Icc le_rfl ht.2)
    exact (hk.add (hcont.intervalIntegrable 0 t)).continuousOn_mul (by fun_prop)
  have hg : IntervalIntegrable g volume 0 t := by
    constructor <;> apply Integrable.of_eval <;> intro i
    · exact (hgi i).1
    · exact (hgi i).2
  ext i
  change fadingBank hH lam chi eta F K hK t i =
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ) (∫ s in (0 : ℝ)..t, g s)
  rw [← (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hg]
  dsimp only [ContinuousLinearMap.proj_apply, g]
  rw [fadingBank, fadingExtension_on hH lam chi K hK ht,
    fadingScalar_integral hH hK t ht, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hsH : s ∈ Icc 0 H := ⟨hs.1, hs.2.trans ht.2⟩
  have hsum : (∑ j, (-a*(F j*Real.exp (-lam*s))) * fadingBank hH lam chi eta F K hK s j) =
      -(a*eta*Real.exp (-lam*s)*fadingScalar lam chi K s)*(∑ j, F j^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [fadingBank, fadingExtension_on hH lam chi K hK hsH]
    ring
  change eta*F i*(Real.exp (-lam*s)*K s -
    (2*lam*chi*Real.exp (-2*lam*s))*fadingScalar lam chi K s) = _
  dsimp only
  rw [hsum, hchi, show -2*lam*s = -lam*s + -lam*s by ring, Real.exp_add]
  ring


end
end MindFormal.A695LearningValue.Direct
