import Mathlib
set_option linter.style.header false

namespace MindFormal.LikelihoodCalculus
noncomputable section
open Set MeasureTheory

theorem point_gain_test (G K ε : ℝ) :
    |G - K| ≤ ε ↔ K ∈ Icc (G - ε) (G + ε) := by
  rw [abs_le, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Exact extrema tests allow nonattained endpoints. -/
theorem uniform_gain_test (I : Set ℝ) (G : ℝ → ℝ) (lo hi K ε : ℝ)
    (hlo : IsGLB (G '' I) lo) (hhi : IsLUB (G '' I) hi) :
    (∀ y ∈ I, |G y - K| ≤ ε) ↔ hi - ε ≤ K ∧ K ≤ lo + ε := by
  constructor
  · intro h
    have hu : hi ≤ K + ε := hhi.2 (by
      rintro _ ⟨y, hy, rfl⟩
      have := (abs_le.mp (h y hy)).2
      linarith)
    have hl : K - ε ≤ lo := hlo.2 (by
      rintro _ ⟨y, hy, rfl⟩
      have := (abs_le.mp (h y hy)).1
      linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩ y hy
    have hu := hhi.1 (mem_image_of_mem G hy)
    have hl := hlo.1 (mem_image_of_mem G hy)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem constant_gain_exists (lo hi ε : ℝ) :
    (∃ K, hi - ε ≤ K ∧ K ≤ lo + ε) ↔ hi - lo ≤ 2 * ε := by
  constructor
  · rintro ⟨K, h₁, h₂⟩
    linarith
  · intro h
    exact ⟨hi - ε, le_rfl, by linarith⟩

def responseResidual (J : ℝ → ℝ) (μ K y : ℝ) : ℝ :=
  J 0 - μ + ∫ t in (0 : ℝ)..y, (deriv J t - K)

/-- F4 uses absolute continuity, hence the actual almost-everywhere derivative. -/
theorem response_residual_identity (J : ℝ → ℝ) (μ K y : ℝ)
    (hJ : AbsolutelyContinuousOnInterval J 0 y) :
    responseResidual J μ K y = J y - (μ + K * y) := by
  unfold responseResidual
  rw [intervalIntegral.integral_sub hJ.intervalIntegrable_deriv intervalIntegrable_const,
    hJ.integral_deriv_eq_sub, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

theorem response_test (I : Set ℝ) (J : ℝ → ℝ) (μ K ε : ℝ)
    (hJ : ∀ y ∈ I, AbsolutelyContinuousOnInterval J 0 y) :
    (∀ y ∈ I, |J y - (μ + K * y)| ≤ ε) ↔
      ∀ y ∈ I, |responseResidual J μ K y| ≤ ε := by
  constructor <;> intro h y hy <;> simpa [response_residual_identity J μ K y (hJ y hy)] using h y hy

theorem actual_response_test (I : Set ℝ) (J actual : ℝ → ℝ) (μ K ε : ℝ)
    (hJ : ∀ y ∈ I, AbsolutelyContinuousOnInterval J 0 y) :
    (∀ y ∈ I, |actual y - (μ + K * y)| ≤ ε) ↔
      ∀ y ∈ I, |responseResidual J μ K y + actual y - J y| ≤ ε := by
  have he (y : ℝ) (hy : y ∈ I) : responseResidual J μ K y + actual y - J y =
      actual y - (μ + K * y) := by
    rw [response_residual_identity J μ K y (hJ y hy)]
    ring
  constructor <;> intro h y hy <;> simpa only [he y hy] using h y hy

theorem comparison_secant_integral (J : ℝ → ℝ) (y h : ℝ)
    (hJ : AbsolutelyContinuousOnInterval J (y - h) (y + h)) :
    (J (y + h) - J (y - h)) / (2 * h) =
      (∫ t in (y - h)..(y + h), deriv J t) / (2 * h) := by
  rw [hJ.integral_deriv_eq_sub]

/-- Every read in an amplitude tube, rather than a selected stochastic process. -/
theorem robust_tube_test (I : Set ℝ) (J target d : ℝ → ℝ) (ε : ℝ)
    (hd : ∀ y ∈ I, 0 ≤ d y) :
    (∀ actual : ℝ → ℝ, (∀ y ∈ I, |actual y - J y| ≤ d y) →
      ∀ y ∈ I, |actual y - target y| ≤ ε) ↔
      ∀ y ∈ I, |J y - target y| + d y ≤ ε := by
  constructor
  · intro h
    let actual : ℝ → ℝ := fun y ↦ J y + if 0 ≤ J y - target y then d y else -d y
    have ht : ∀ y ∈ I, |actual y - J y| ≤ d y := by
      intro y hy
      dsimp [actual]
      split_ifs <;> simp [abs_of_nonneg (hd y hy)]
    intro y hy
    have he := h actual ht y hy
    dsimp [actual] at he
    split_ifs at he with hs
    · rw [abs_of_nonneg hs]
      rw [abs_of_nonneg (by linarith [hd y hy])] at he
      linarith
    · rw [abs_of_neg (lt_of_not_ge hs)]
      rw [abs_of_nonpos (by linarith [hd y hy])] at he
      linarith
  · intro h actual ha y hy
    exact (abs_sub_le (actual y) (J y) (target y)).trans
      (by linarith [ha y hy, h y hy])

theorem amplitude_has_no_gain_bound {d : ℝ} (hd : 0 ≤ d) (M : ℝ) :
    (∀ y : ℝ, |d * Real.sin (M * y)| ≤ d) ∧
      HasDerivAt (fun y : ℝ ↦ d * Real.sin (M * y)) (d * M) 0 := by
  constructor
  · intro y
    rw [abs_mul, abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hd).trans_eq (mul_one d)
  · convert (((hasDerivAt_id (0 : ℝ)).const_mul M).sin).const_mul d using 1 <;> simp

theorem secant_tube_bound (J actual d : ℝ → ℝ) (y h : ℝ) (hh : 0 < h)
    (hplus : |actual (y + h) - J (y + h)| ≤ d (y + h))
    (hminus : |actual (y - h) - J (y - h)| ≤ d (y - h)) :
    |(actual (y + h) - actual (y - h)) / (2 * h) -
      (J (y + h) - J (y - h)) / (2 * h)| ≤ (d (y + h) + d (y - h)) / (2 * h) := by
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * h)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : (actual (y + h) - actual (y - h)) - (J (y + h) - J (y - h)) =
      (actual (y + h) - J (y + h)) - (actual (y - h) - J (y - h)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hplus hminus)

end
end MindFormal.LikelihoodCalculus
