import MindFormal.Tools.ActivityConvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory
open scoped BigOperators

def expSeries : ℕ → ℝ → ℝ
  | 0, _ => 1
  | d + 1, t => expSeries d t + t ^ (d + 1) / (d + 1).factorial

theorem expSeries_sum (d : ℕ) (t : ℝ) :
    expSeries d t = ∑ m ∈ Finset.range (d + 1), t ^ m / m.factorial := by
  induction d with
  | zero => simp [expSeries]
  | succ d ih =>
    simpa only [expSeries, ih] using
      (Finset.sum_range_succ (fun m : ℕ ↦ t ^ m / (m.factorial : ℝ)) (d + 1)).symm

theorem expSeries_zero (d : ℕ) : expSeries d 0 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [expSeries, ih]

theorem expSeries_deriv (d : ℕ) (t : ℝ) :
    HasDerivAt (expSeries (d + 1)) (expSeries d t) t := by
  induction d with
  | zero => simpa [expSeries] using (hasDerivAt_id t).const_add 1
  | succ d ih =>
    have hp := ((hasDerivAt_id t).pow (d + 2)).div_const ((d + 2).factorial : ℝ)
    have hp' : HasDerivAt (fun x : ℝ ↦ x ^ (d + 2) / (d + 2).factorial)
        (t ^ (d + 1) / (d + 1).factorial) t := by
      apply hp.congr_deriv
      simp only [id_eq, mul_one, show d + 2 - 1 = d + 1 by omega]
      rw [show d + 2 = (d + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      field_simp
    exact ih.add hp'

theorem expSeries_continuous (d : ℕ) : Continuous (expSeries d) := by
  induction d with
  | zero => exact continuous_const
  | succ d ih => exact ih.add ((continuous_id.pow _).div_const _)

def depthKernel (ν : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  1 - Real.exp (-ν * t) * expSeries d (ν * t)

theorem depthKernel_continuous (ν : ℝ) (d : ℕ) : Continuous (depthKernel ν d) := by
  exact continuous_const.sub ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).mul
    ((expSeries_continuous d).comp (continuous_const.mul continuous_id)))

theorem depthKernel_zero (ν : ℝ) (d : ℕ) : depthKernel ν d 0 = 0 := by
  simp [depthKernel, expSeries_zero]

theorem depthKernel_convolution {ν : ℝ} (hν : 0 < ν) (d : ℕ) (t : ℝ) :
    expConv ν 0 (depthKernel ν d) t = depthKernel ν (d + 1) t := by
  let F := fun s : ℝ ↦ (Real.exp (ν * s) - expSeries (d + 1) (ν * s)) / ν
  have hd (s : ℝ) : HasDerivAt F
      (Real.exp (ν * s) * depthKernel ν d s) s := by
    have hs := (expSeries_deriv d (ν * s)).comp s ((hasDerivAt_id s).const_mul ν)
    have he := (((hasDerivAt_id s).const_mul ν).exp.sub hs).div_const ν
    apply he.congr_deriv
    dsimp [F, depthKernel]
    have hc : Real.exp (ν * s) * Real.exp (-ν * s) = 1 := by
      rw [← Real.exp_add, show ν * s + -ν * s = 0 by ring, Real.exp_zero]
    simp only [neg_mul] at hc
    simp only [mul_one]
    field_simp
    linear_combination (expSeries d (ν * s)) * hc
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (depthKernel_continuous ν d)).intervalIntegrable 0 t)
  rw [expConv, hi]
  simp only [F, mul_zero, Real.exp_zero, expSeries_zero, sub_self, zero_div,
    sub_zero, mul_zero, zero_add, depthKernel]
  have hn := hν.ne'
  have hc : Real.exp (-ν * t) * Real.exp (ν * t) = 1 := by
    rw [← Real.exp_add, show -ν * t + ν * t = 0 by ring, Real.exp_zero]
  simp only [neg_mul] at hc
  field_simp
  linear_combination hc

theorem depthKernel_nonneg {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (d : ℕ) :
    0 ≤ depthKernel ν d t := by
  induction d generalizing t with
  | zero =>
    simp only [depthKernel, expSeries, mul_one]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  | succ d ih =>
    rw [← depthKernel_convolution hν d t, expConv]
    apply mul_nonneg (Real.exp_pos _).le
    simp only [zero_add]
    apply mul_nonneg hν.le
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact mul_nonneg (Real.exp_pos _).le (ih hs.1)

theorem expConv_constant {ν : ℝ} (hν : 0 < ν) (M t : ℝ) :
    expConv ν 0 (fun _ ↦ M) t = M * depthKernel ν 0 t := by
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  simp only [mul_zero, zero_add, depthKernel, expSeries, mul_one]
  linear_combination M * expKernel_integral hν t

theorem expConv_scale (ν A t : ℝ) (f : ℝ → ℝ) :
    expConv ν 0 (fun s ↦ A * f s) t = A * expConv ν 0 f t := by
  have he : (fun s ↦ Real.exp (ν * s) * (A * f s)) =
      fun s ↦ A * (Real.exp (ν * s) * f s) := by funext s; ring
  simp only [expConv, he, intervalIntegral.integral_const_mul]
  ring

/-- Each nonzero incoming route edge pays one further integration. The
finite exponential sum is obtained from the proved convolution recurrence,
not supplied as a trajectory enclosure. -/
theorem route_depth_bound {ι : Type*} [Fintype ι]
    {ν M Γ H : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) (hΓ : 0 ≤ Γ)
    (depth : ι → ℕ) (c : ι → ι → ℝ) (hc : ∀ i k, 0 ≤ c i k)
    (hrow : ∀ i, ∑ k, c i k ≤ Γ)
    (hedge : ∀ i k, depth i ≠ 0 → 0 < c i k → depth k + 1 = depth i)
    (x T : ℝ → ι → ℝ)
    (hT : ∀ i, IntervalIntegrable (fun t ↦ T t i) volume 0 H)
    (hx : ∀ t ∈ Icc 0 H, ∀ i, x t i = expConv ν 0 (fun s ↦ T s i) t)
    (hhead : ∀ t ∈ Icc 0 H, ∀ i, depth i = 0 → T t i ≤ M)
    (hroute : ∀ t ∈ Icc 0 H, ∀ i, depth i ≠ 0 → T t i ≤ ∑ k, c i k * x t k) :
    ∀ t ∈ Icc 0 H, ∀ i, x t i ≤ M * Γ ^ depth i * depthKernel ν (depth i) t := by
  have hall (d : ℕ) : ∀ i, depth i = d → ∀ t ∈ Icc 0 H,
      x t i ≤ M * Γ ^ d * depthKernel ν d t := by
    induction d with
    | zero =>
      intro i hi t ht
      rw [hx t ht i]
      have he := expConv_mono (x₀ := 0) (x₀' := 0) hν ht.1 le_rfl
        ((hT i).mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
          exact Icc_subset_Icc le_rfl ht.2)) intervalIntegrable_const
        (fun s hs ↦ hhead s ⟨hs.1, hs.2.trans ht.2⟩ i hi)
      simpa only [expConv_constant hν M t, pow_zero, mul_one] using he
    | succ d ih =>
      intro i hi t ht
      have hn : depth i ≠ 0 := by omega
      have hb (s : ℝ) (hs : s ∈ Icc 0 t) :
          T s i ≤ (M * Γ ^ (d + 1)) * depthKernel ν d s := by
        let A := M * Γ ^ d * depthKernel ν d s
        have hA : 0 ≤ A := mul_nonneg (mul_nonneg hM (pow_nonneg hΓ _))
          (depthKernel_nonneg hν hs.1 d)
        have hh : ∑ k, c i k * x s k ≤ (∑ k, c i k) * A := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro k _
          by_cases hp : 0 < c i k
          · apply mul_le_mul_of_nonneg_left _ (hc i k)
            exact ih k (by have := hedge i k hn hp; omega) s
              ⟨hs.1, hs.2.trans ht.2⟩
          · have hz : c i k = 0 := le_antisymm (le_of_not_gt hp) (hc i k)
            simp only [hz, zero_mul, le_refl]
        calc
          T s i ≤ ∑ k, c i k * x s k := hroute s ⟨hs.1, hs.2.trans ht.2⟩ i hn
          _ ≤ Γ * A := hh.trans (mul_le_mul_of_nonneg_right (hrow i) hA)
          _ = _ := by dsimp [A]; rw [pow_succ]; ring
      rw [hx t ht i]
      have he := expConv_mono (x₀ := 0) (x₀' := 0) hν ht.1 le_rfl
        ((hT i).mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
          exact Icc_subset_Icc le_rfl ht.2))
        (((depthKernel_continuous ν d).const_mul (M * Γ ^ (d + 1))).intervalIntegrable 0 t) hb
      simpa only [expConv_scale, depthKernel_convolution hν] using he
  intro t ht i
  exact hall (depth i) i rfl t ht

end
end MindFormal.A630TwoRaces
