import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Three facts with no mind in them, for the activity corridor of 02.20 (RP5)–(RP9): a one-sided
barrier for a path whose increments are at most an integral plus a bounded path's increment; the
exponential convolution m(t) = e^{−νt}x₀ + ν∫₀ᵗ e^{−ν(t−w)}T(w)dw of an integrable target, which
satisfies m(t) − m(a) = ∫ₐᵗ ν(T − m); and Grönwall's bound for a continuous nonnegative function
bounded by a constant plus a multiple of its own integral.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter Topology

/-- A continuous path w on [t0,t1] that starts nonpositive, whose increment from any a to t1 is at
most the integral of D plus the increment of a path M bounded by b, and with D ≤ B wherever w > 0
(B ≥ 0 integrable), ends at most ∫B + 2b. -/
theorem barrier_upper_le {t0 t1 b : ℝ} (h01 : t0 ≤ t1) (w D B M : ℝ → ℝ)
    (hw : ContinuousOn w (Icc t0 t1)) (hD : IntervalIntegrable D volume t0 t1)
    (hB : IntervalIntegrable B volume t0 t1) (hB0 : ∀ s ∈ Icc t0 t1, 0 ≤ B s)
    (hM : ∀ s ∈ Icc t0 t1, |M s| ≤ b)
    (hinc : ∀ a ∈ Icc t0 t1, (∀ s ∈ Ioc a t1, 0 < w s) →
      w t1 - w a ≤ (∫ s in a..t1, D s) + (M t1 - M a))
    (hpos : ∀ s ∈ Icc t0 t1, 0 < w s → D s ≤ B s) (hw0 : w t0 ≤ 0) :
    w t1 ≤ (∫ s in t0..t1, B s) + 2 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hM t0 ⟨le_rfl, h01⟩)
  have hBint : 0 ≤ ∫ s in t0..t1, B s := intervalIntegral.integral_nonneg h01 hB0
  by_cases hend : w t1 ≤ 0
  · linarith
  rw [not_le] at hend
  set S := Icc t0 t1 ∩ w ⁻¹' Iic 0 with hS
  have hSc : IsClosed S := hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨t0, ⟨le_rfl, h01⟩, hw0⟩
  have hSb : BddAbove S := ⟨t1, fun s hs ↦ hs.1.2⟩
  set τ := sSup S with hτ
  have hτS : τ ∈ S := hSc.csSup_mem hSne hSb
  have hτ0 : t0 ≤ τ := le_csSup hSb ⟨⟨le_rfl, h01⟩, hw0⟩
  have hτ1 : τ ≤ t1 := hτS.1.2
  have hwτ : w τ ≤ 0 := hτS.2
  have hτlt : τ < t1 := lt_of_le_of_ne hτ1 (fun he ↦ by rw [he] at hwτ; linarith)
  have hafter (s : ℝ) (hs : s ∈ Ioc τ t1) : 0 < w s := by
    rcases eq_or_lt_of_le hs.2 with he | hlt
    · rw [he]; exact hend
    · by_contra hns
      rw [not_lt] at hns
      have : s ≤ τ := le_csSup hSb ⟨⟨hτ0.trans hs.1.le, hs.2⟩, hns⟩
      linarith [hs.1]
  have hDsub : IntervalIntegrable D volume τ t1 := hD.mono_set (by
    rw [uIcc_of_le hτ1, uIcc_of_le h01]
    exact Icc_subset_Icc hτ0 le_rfl)
  have hBsub : IntervalIntegrable B volume τ t1 := hB.mono_set (by
    rw [uIcc_of_le hτ1, uIcc_of_le h01]
    exact Icc_subset_Icc hτ0 le_rfl)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hτ1 hDsub hBsub (fun s hs ↦
    hpos s ⟨hτ0.trans hs.1.le, hs.2.le⟩ (hafter s ⟨hs.1, hs.2.le⟩))
  have hsplit : (∫ s in t0..t1, B s) = (∫ s in t0..τ, B s) + ∫ s in τ..t1, B s :=
    (intervalIntegral.integral_add_adjacent_intervals (hB.mono_set (by
      rw [uIcc_of_le hτ0, uIcc_of_le h01]
      exact Icc_subset_Icc le_rfl hτ1)) hBsub).symm
  have hfirst : 0 ≤ ∫ s in t0..τ, B s :=
    intervalIntegral.integral_nonneg hτ0 (fun s hs ↦ hB0 s ⟨hs.1, hs.2.trans hτ1⟩)
  have hi := hinc τ ⟨hτ0, hτ1⟩ hafter
  have hM1 := abs_le.mp (hM t1 ⟨h01, le_rfl⟩)
  have hMτ := abs_le.mp (hM τ ⟨hτ0, hτ1⟩)
  linarith [hM1.2, hMτ.1]

/-- The exponential convolution of a target T from x₀ at rate ν: e^{−νt}x₀ + ν∫₀ᵗ e^{−ν(t−w)}T(w)dw,
written as e^{−νt}(x₀ + ν∫₀ᵗ e^{νw}T(w)dw). -/
def expConv (ν x₀ : ℝ) (T : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-ν * t) * (x₀ + ν * ∫ w in (0:ℝ)..t, Real.exp (ν * w) * T w)

theorem expConv_eq (ν x₀ : ℝ) (T : ℝ → ℝ) (t : ℝ) :
    expConv ν x₀ T t =
      Real.exp (-ν * t) * x₀ + ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * T w := by
  unfold expConv
  rw [mul_add]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext w
  have : Real.exp (-ν * (t - w)) = Real.exp (-ν * t) * Real.exp (ν * w) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

theorem expConv_zero (ν x₀ : ℝ) (T : ℝ → ℝ) : expConv ν x₀ T 0 = x₀ := by
  simp [expConv]

/-- The convolution of a target in [0,M] from x₀ ≥ 0 at rate ν > 0 stays in [0, max(x₀, M)]. -/
theorem expConv_bounds {ν x₀ M t : ℝ} {T : ℝ → ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (hx₀ : 0 ≤ x₀)
    (hT : IntervalIntegrable T volume 0 t) (hT0 : ∀ w ∈ Icc 0 t, 0 ≤ T w)
    (hTM : ∀ w ∈ Icc 0 t, T w ≤ M) :
    0 ≤ expConv ν x₀ T t ∧ expConv ν x₀ T t ≤ max x₀ M := by
  have hint : ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * T w ≤
      ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * M := by
    apply intervalIntegral.integral_mono_on ht
    · exact hT.continuousOn_mul (by fun_prop)
    · exact (by fun_prop : Continuous fun w ↦ Real.exp (-ν * (t - w)) * M).intervalIntegrable _ _
    · intro w hw
      exact mul_le_mul_of_nonneg_left (hTM w hw) (Real.exp_pos _).le
  have hnn : 0 ≤ ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * T w :=
    intervalIntegral.integral_nonneg ht fun w hw ↦ mul_nonneg (Real.exp_pos _).le (hT0 w hw)
  have hexp : ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * M = M * (1 - Real.exp (-ν * t)) := by
    rw [intervalIntegral.integral_mul_const]
    have hd : ∀ w ∈ uIcc (0:ℝ) t, HasDerivAt (fun w ↦ Real.exp (-ν * (t - w)) / ν)
        (Real.exp (-ν * (t - w))) w := by
      intro w _
      have h1 : HasDerivAt (fun w ↦ -ν * (t - w)) ν w := by
        have := ((hasDerivAt_id w).const_sub t).const_mul (-ν)
        simpa using this
      have h2 := h1.exp.div_const ν
      convert h2 using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun w ↦ Real.exp (-ν * (t - w))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    field_simp
  have he0 : 0 ≤ Real.exp (-ν * t) := (Real.exp_pos _).le
  have he1 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [expConv_eq]
  constructor
  · have := mul_nonneg hν.le hnn
    positivity
  · have h1 := mul_le_mul_of_nonneg_left hint hν.le
    have hm1 : x₀ ≤ max x₀ M := le_max_left _ _
    have hm2 : M ≤ max x₀ M := le_max_right _ _
    nlinarith

/-- The convolution is monotone in its start and, on [0,t], in its target. -/
theorem expConv_mono {ν x₀ x₀' t : ℝ} {T T' : ℝ → ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (hx : x₀ ≤ x₀')
    (hT : IntervalIntegrable T volume 0 t) (hT' : IntervalIntegrable T' volume 0 t)
    (hle : ∀ w ∈ Icc 0 t, T w ≤ T' w) : expConv ν x₀ T t ≤ expConv ν x₀' T' t := by
  rw [expConv_eq, expConv_eq]
  have hint : ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * T w ≤
      ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * T' w :=
    intervalIntegral.integral_mono_on ht (hT.continuousOn_mul (by fun_prop))
      (hT'.continuousOn_mul (by fun_prop))
      fun w hw ↦ mul_le_mul_of_nonneg_left (hle w hw) (Real.exp_pos _).le
  exact add_le_add (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hint hν.le)

/-- ν∫₀ᵗ e^{−ν(t−w)} dw = 1 − e^{−νt}. -/
theorem expKernel_integral {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) = 1 - Real.exp (-ν * t) := by
  have hd : ∀ w ∈ uIcc (0:ℝ) t, HasDerivAt (fun w ↦ Real.exp (-ν * (t - w)) / ν)
      (Real.exp (-ν * (t - w))) w := by
    intro w _
    have h1 : HasDerivAt (fun w ↦ -ν * (t - w)) ν w := by
      have := ((hasDerivAt_id w).const_sub t).const_mul (-ν)
      simpa using this
    have h2 := h1.exp.div_const ν
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun w ↦ Real.exp (-ν * (t - w))).intervalIntegrable _ _)]
  simp only [sub_self, sub_zero, mul_zero, Real.exp_zero]
  field_simp

/-- Two convolutions from x₀ and x̄₀ with |x₀ − x̄₀| ≤ d₀ differ by at most d₀ plus the convolution
of the targets' absolute difference. -/
theorem expConv_sub_le {ν x₀ xb₀ t d₀ : ℝ} {T Tb : ℝ → ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    (hT : IntervalIntegrable T volume 0 t) (hTb : IntervalIntegrable Tb volume 0 t)
    (hd : |x₀ - xb₀| ≤ d₀) :
    |expConv ν x₀ T t - expConv ν xb₀ Tb t| ≤
      d₀ + ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * |T w - Tb w| := by
  have he_c : Continuous fun w ↦ Real.exp (-ν * (t - w)) := by fun_prop
  have hi1 : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * T w) volume 0 t :=
    hT.continuousOn_mul he_c.continuousOn
  have hi2 : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * Tb w) volume 0 t :=
    hTb.continuousOn_mul he_c.continuousOn
  have hdiff : (∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * T w) -
      (∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * Tb w) =
      ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * (T w - Tb w) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun w _ ↦ by simp only [mul_sub]
  have habs : |∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * (T w - Tb w)| ≤
      ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * |T w - Tb w| := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans (le_of_eq ?_)
    exact intervalIntegral.integral_congr fun w _ ↦ by
      simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
  have he1 : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hx0 : |Real.exp (-ν * t) * (x₀ - xb₀)| ≤ d₀ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have := abs_nonneg (x₀ - xb₀)
    nlinarith [Real.exp_pos (-ν * t)]
  rw [expConv_eq, expConv_eq]
  have hrw : Real.exp (-ν * t) * x₀ + ν * (∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * T w) -
      (Real.exp (-ν * t) * xb₀ + ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * Tb w) =
      Real.exp (-ν * t) * (x₀ - xb₀) +
        ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * (T w - Tb w) := by
    rw [← hdiff]; ring
  rw [hrw]
  refine (abs_add_le _ _).trans ?_
  have hν' : |ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * (T w - Tb w)| ≤
      ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * |T w - Tb w| := by
    rw [abs_mul, abs_of_pos hν]
    exact mul_le_mul_of_nonneg_left habs hν.le
  linarith

/-- THE WEIGHTED BOUND. If |f| ≤ C_a·a + C_b·b + C₀ + C_φ·φ on [0,t] (all nonnegative, a, b, φ ≥ 0,
everything integrable), the convolutions ν∫e^{−ν(t−w)}a and ν∫e^{−ν(t−w)}b are at most Δ_a, Δ_b,
and t ≤ H, then ν∫₀ᵗe^{−ν(t−w)}|f| ≤ C_aΔ_a + C_bΔ_b + C₀(1 − e^{−νH}) + νC_φ∫₀ᵗφ. -/
theorem expConv_weighted_le {ν t H Ca Cb C0 Cφ Δa Δb : ℝ} {f a b φ : ℝ → ℝ} (hν : 0 < ν)
    (ht : 0 ≤ t) (htH : t ≤ H) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hC0 : 0 ≤ C0) (hCφ : 0 ≤ Cφ)
    (hfi : IntervalIntegrable f volume 0 t) (hai : IntervalIntegrable a volume 0 t)
    (hbi : IntervalIntegrable b volume 0 t) (hφi : IntervalIntegrable φ volume 0 t)
    (hφ0 : ∀ w ∈ Icc 0 t, 0 ≤ φ w)
    (hf : ∀ w ∈ Icc 0 t, |f w| ≤ Ca * a w + Cb * b w + C0 + Cφ * φ w)
    (hΔa : ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * a w ≤ Δa)
    (hΔb : ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * b w ≤ Δb) :
    ν * ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * |f w| ≤
      Ca * Δa + Cb * Δb + C0 * (1 - Real.exp (-ν * H)) + ν * Cφ * ∫ w in (0:ℝ)..t, φ w := by
  have he_c : Continuous fun w ↦ Real.exp (-ν * (t - w)) := by fun_prop
  have hea : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * a w) volume 0 t :=
    hai.continuousOn_mul he_c.continuousOn
  have heb : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * b w) volume 0 t :=
    hbi.continuousOn_mul he_c.continuousOn
  have heφ : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * φ w) volume 0 t :=
    hφi.continuousOn_mul he_c.continuousOn
  have he1 : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w))) volume 0 t :=
    he_c.intervalIntegrable _ _
  have hef : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * |f w|) volume 0 t :=
    hfi.abs.continuousOn_mul he_c.continuousOn
  set Ia := ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * a w
  set Ib := ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * b w
  set Ie := ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w))
  set Iφ := ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * φ w
  have hsum : IntervalIntegrable (fun w ↦ Ca * (Real.exp (-ν * (t - w)) * a w) +
      Cb * (Real.exp (-ν * (t - w)) * b w) + C0 * Real.exp (-ν * (t - w)) +
      Cφ * (Real.exp (-ν * (t - w)) * φ w)) volume 0 t :=
    (((hea.const_mul Ca).add (heb.const_mul Cb)).add (he1.const_mul C0)).add (heφ.const_mul Cφ)
  have hmono : ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * |f w| ≤
      ∫ w in (0:ℝ)..t, (Ca * (Real.exp (-ν * (t - w)) * a w) +
        Cb * (Real.exp (-ν * (t - w)) * b w) + C0 * Real.exp (-ν * (t - w)) +
        Cφ * (Real.exp (-ν * (t - w)) * φ w)) := by
    apply intervalIntegral.integral_mono_on ht hef hsum
    intro w hw
    have := mul_le_mul_of_nonneg_left (hf w hw) (Real.exp_pos (-ν * (t - w))).le
    linarith
  have hsplit : ∫ w in (0:ℝ)..t, (Ca * (Real.exp (-ν * (t - w)) * a w) +
        Cb * (Real.exp (-ν * (t - w)) * b w) + C0 * Real.exp (-ν * (t - w)) +
        Cφ * (Real.exp (-ν * (t - w)) * φ w)) = Ca * Ia + Cb * Ib + C0 * Ie + Cφ * Iφ := by
    rw [intervalIntegral.integral_add (((hea.const_mul Ca).add (heb.const_mul Cb)).add
        (he1.const_mul C0)) (heφ.const_mul Cφ),
      intervalIntegral.integral_add ((hea.const_mul Ca).add (heb.const_mul Cb)) (he1.const_mul C0),
      intervalIntegral.integral_add (hea.const_mul Ca) (heb.const_mul Cb),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hIφ : Iφ ≤ ∫ w in (0:ℝ)..t, φ w := by
    apply intervalIntegral.integral_mono_on ht heφ hφi
    intro w hw
    have : Real.exp (-ν * (t - w)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hw.2])
    nlinarith [hφ0 w hw, Real.exp_pos (-ν * (t - w))]
  have hIe : ν * Ie ≤ 1 - Real.exp (-ν * H) := by
    rw [expKernel_integral hν t]
    have : Real.exp (-ν * H) ≤ Real.exp (-ν * t) := Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hmono.trans (le_of_eq hsplit)) hν.le
  have h2 : ν * (Ca * Ia) ≤ Ca * Δa := by nlinarith [mul_le_mul_of_nonneg_left hΔa hCa]
  have h3 : ν * (Cb * Ib) ≤ Cb * Δb := by nlinarith [mul_le_mul_of_nonneg_left hΔb hCb]
  have h4 : ν * (C0 * Ie) ≤ C0 * (1 - Real.exp (-ν * H)) := by
    nlinarith [mul_le_mul_of_nonneg_left hIe hC0]
  have h5 : ν * (Cφ * Iφ) ≤ ν * Cφ * ∫ w in (0:ℝ)..t, φ w := by
    nlinarith [mul_le_mul_of_nonneg_left hIφ (mul_nonneg hν.le hCφ)]
  nlinarith


/-- A constant is absolutely continuous on every interval. -/
theorem ac_const_of (c : ℝ) {a b : ℝ} : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (contDiff_const (c := c)).contDiffOn.absolutelyContinuousOnInterval

/-- THE CONVOLUTION'S INTEGRAL EQUATION. For T integrable on [0,b], the convolution is absolutely
continuous on [0,b] and changes between any two times of [0,b] by the integral of ν(T − m). -/
theorem expConv_integral {ν x₀ b : ℝ} {T : ℝ → ℝ} (hb : 0 ≤ b)
    (hT : IntervalIntegrable T volume 0 b) :
    AbsolutelyContinuousOnInterval (expConv ν x₀ T) 0 b ∧
    ∀ a t, 0 ≤ a → a ≤ t → t ≤ b →
      expConv ν x₀ T t - expConv ν x₀ T a = ∫ w in a..t, ν * (T w - expConv ν x₀ T w) := by
  set m := expConv ν x₀ T
  have hE : ContDiff ℝ 1 (fun t ↦ Real.exp (-ν * t)) := by fun_prop
  have hEw : Continuous (fun w ↦ Real.exp (ν * w)) := by fun_prop
  have hET : IntervalIntegrable (fun w ↦ Real.exp (ν * w) * T w) volume 0 b :=
    hT.continuousOn_mul hEw.continuousOn
  have hF : AbsolutelyContinuousOnInterval
      (fun t ↦ x₀ + ν * ∫ w in (0:ℝ)..t, Real.exp (ν * w) * T w) 0 b :=
    (ac_const_of x₀).fun_add ((hET.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc).const_mul ν)
  have hm : AbsolutelyContinuousOnInterval m 0 b :=
    hE.contDiffOn.absolutelyContinuousOnInterval.fun_mul hF
  refine ⟨hm, fun a t ha hat htb ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc 0 b := by
    rw [uIcc_of_le hat, uIcc_of_le hb]; exact Icc_subset_Icc ha htb
  have hmt := hm.mono hsub
  rw [← hmt.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hET.ae_hasDerivAt_integral] with w hw hwI
  have hwI' : w ∈ uIcc 0 b := by
    rw [uIoc_of_le hat] at hwI
    rw [uIcc_of_le hb]
    exact ⟨ha.trans hwI.1.le, hwI.2.trans htb⟩
  have hI := hw hwI' 0 left_mem_uIcc
  have hEd : HasDerivAt (fun t ↦ Real.exp (-ν * t)) (Real.exp (-ν * w) * (-ν)) w := by
    simpa using ((hasDerivAt_id w).const_mul (-ν)).exp
  have hFd := (hI.const_mul ν).const_add x₀
  have hd := hEd.mul hFd
  have hdm : HasDerivAt m (ν * (T w - m w)) w := by
    refine hd.congr_deriv ?_
    simp only [m, expConv]
    have : Real.exp (-ν * w) * Real.exp (ν * w) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    linear_combination (ν * T w) * this
  exact hdm.deriv

/-- GRÖNWALL'S BOUND WITH A CONSTANT TERM. A continuous nonnegative function on [0,b] bounded by
A + c∫₀ᵗ φ, with c ≥ 0, is bounded by A·e^{ct}. -/
theorem le_mul_exp_of_le_add_integral {φ : ℝ → ℝ} {A c b : ℝ} (hc : 0 ≤ c)
    (hφ : Continuous φ) (h0 : ∀ t, 0 ≤ φ t)
    (hle : ∀ t ∈ Icc 0 b, φ t ≤ A + c * ∫ s in (0:ℝ)..t, φ s) :
    ∀ t ∈ Icc 0 b, φ t ≤ A * Real.exp (c * t) := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ s in (0:ℝ)..t, φ s
  have hΦc : ContinuousOn Φ (Icc 0 b) :=
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hφ.intervalIntegrable _ _) 0).continuousOn
  have hΦd : ∀ x ∈ Ico 0 b, HasDerivWithinAt Φ (φ x) (Ici x) x := fun x _ ↦
    (intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt).hasDerivWithinAt
  have hΦ0 : ∀ t ∈ Icc 0 b, 0 ≤ Φ t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ h0 s
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := Φ) (f' := φ) (δ := 0) (K := c)
    (ε := A) hΦc hΦd (by simp [Φ]) (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x), Real.norm_eq_abs,
        abs_of_nonneg (hΦ0 x ⟨hx.1, hx.2.le⟩)]
      have := hle x ⟨hx.1, hx.2.le⟩
      linarith)
  intro t ht
  have hΦt : Φ t ≤ gronwallBound 0 c A t := by
    have := hg t ht
    rw [Real.norm_eq_abs, sub_zero] at this
    exact (le_abs_self _).trans this
  have h1 := hle t ht
  rcases hc.lt_or_eq with hcp | hc0
  · rw [gronwallBound_of_K_ne_0 hcp.ne'] at hΦt
    simp only [zero_mul, zero_add] at hΦt
    have : c * Φ t ≤ A * (Real.exp (c * t) - 1) := by
      have h := mul_le_mul_of_nonneg_left hΦt hc
      have he : c * (A / c * (Real.exp (c * t) - 1)) = A * (Real.exp (c * t) - 1) := by
        field_simp
      linarith
    linarith
  · subst hc0
    simp only [zero_mul, add_zero, Real.exp_zero, mul_one] at h1 ⊢
    exact h1

/-- The affine-forcing form of the same integral Grönwall bound. The existing
constant-forcing theorem is applied to φ+F/c, preserving the sharp exponential
coefficient instead of replacing F·t by its horizon maximum. -/
theorem le_affine_exp_of_le_add_integral {φ : ℝ → ℝ} {A c F H : ℝ}
    (hc : 0 < c) (hF : 0 ≤ F) (hφ : Continuous φ) (h0 : ∀ t, 0 ≤ φ t)
    (hle : ∀ t ∈ Icc 0 H, φ t ≤ A + F * t + c * ∫ r in (0 : ℝ)..t, φ r) :
    ∀ t ∈ Icc 0 H,
      φ t ≤ A * Real.exp (c * t) + F * (Real.exp (c * t) - 1) / c := by
  have hs := le_mul_exp_of_le_add_integral (φ := fun t ↦ φ t + F / c)
    (A := A + F / c) (b := H) hc.le (hφ.add continuous_const)
    (fun t ↦ add_nonneg (h0 t) (div_nonneg hF hc.le)) (by
      intro t ht
      rw [intervalIntegral.integral_add (hφ.intervalIntegrable _ _) intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have he : c * (t * (F / c)) = F * t := by field_simp
      have hh := hle t ht
      nlinarith)
  intro t ht
  calc
    φ t ≤ (A + F / c) * Real.exp (c * t) - F / c := by linarith [hs t ht]
    _ = _ := by ring

end
end MindFormal
