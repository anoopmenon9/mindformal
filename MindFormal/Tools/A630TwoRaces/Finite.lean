import MindFormal.Tools.Corridor
import MindFormal.Tools.ActivityConvolution
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory

/-- TR1.14's scalar integration step, retaining the propagation of the
signed pulse through the old relations. The convolution discrepancy and
local target bound are pathwise inputs here; the Run adapter derives them. -/
theorem signed_convolution_bound {I : Type*} [Fintype I]
    {H ν b Q W P : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (hb : 0 ≤ b) (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (e : C(ℝ, I → ℝ)) (f : I → ℝ → ℝ)
    (hi : ∀ i, IntervalIntegrable (f i) volume 0 H)
    (hf : ∀ t ∈ Icc 0 H, ∀ i,
      |f i t| ≤ Q + W * P + W * ‖e t‖)
    (he : ∀ t ∈ Icc 0 H, ∀ i,
      |e t i| ≤ 2 * b + ν * ∫ s in (0 : ℝ)..t,
        Real.exp (-ν * (t - s)) * |f i s|) :
    ∀ t ∈ Icc 0 H, ‖e t‖ ≤
      (2 * b + Q + W * (1 - Real.exp (-ν * H))*P) * Real.exp (ν * W * H) := by
  let A := 2 * b + Q + W * (1 - Real.exp (-ν * H))*P
  have hdec : 0 ≤ 1-Real.exp (-ν * H) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hineq (t : ℝ) (ht : t ∈ Icc 0 H) :
      ‖e t‖ ≤ A + (ν * W) * ∫ s in (0 : ℝ)..t, ‖e s‖ := by
    apply (pi_norm_le_iff_of_nonneg (by
      have := intervalIntegral.integral_nonneg (μ := volume) ht.1
        (fun s (_ : s ∈ Icc 0 t) ↦ norm_nonneg (e s))
      positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    have hbnd := expConv_weighted_le (f := f i)
      (a := fun _ ↦ (0 : ℝ)) (b := fun _ ↦ (0 : ℝ))
      (φ := fun s ↦ ‖e s‖) (Ca := 0) (Cb := 0) (C0 := Q+W * P)
      (Cφ := W) (Δa := 0) (Δb := 0) hν ht.1 ht.2 le_rfl le_rfl
      (by positivity) hW
      ((hi i).mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl ht.2))
      intervalIntegrable_const intervalIntegrable_const
      (e.continuous.norm.intervalIntegrable _ _)
      (fun s _ ↦ norm_nonneg _) (fun s hs ↦ by
        simpa only [zero_mul, zero_add] using hf s ⟨hs.1, hs.2.trans ht.2⟩ i)
      (by simp) (by simp)
    have hqe : Q * Real.exp (-ν * H) ≥ 0 := mul_nonneg hQ (Real.exp_pos _).le
    have hh := he t ht i
    change |e t i| ≤ _
    dsimp only [A]
    simp only [zero_mul, zero_add] at hbnd
    nlinarith
  have hg := pathwise_integral_gronwall hA (mul_nonneg hν.le hW)
    (fun t ↦ ‖e t‖) e.continuous.norm (fun _ _ ↦ norm_nonneg _) hineq
  intro t ht
  exact (hg t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hν.le hW))) hA)

end
end MindFormal.A630TwoRaces
