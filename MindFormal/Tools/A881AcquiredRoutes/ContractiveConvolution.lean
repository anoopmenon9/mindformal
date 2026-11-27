import MindFormal.Tools.A881NativeBudgets.Convolution
set_option linter.style.header false

/-! Closing a reflected convolution comparison with contraction L<1.
The entering error is paid once, rather than amplified by 1/(1-L). -/
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory

variable {I : Type*} [Fintype I]

theorem contractive_convolution_bound {H ν E₀ dT b L : ℝ}
    (hH : 0 ≤ H) (hν : 0 < ν) (hE : 0 ≤ E₀) (hdT : 0 ≤ dT)
    (hb : 0 ≤ b) (hL : 0 ≤ L) (hL1 : L < 1)
    (x y : ℝ → I → ℝ) (hx : ContinuousOn x (Icc 0 H))
    (hy : ContinuousOn y (Icc 0 H)) (T R : I → ℝ → ℝ)
    (hT : ∀ i, IntervalIntegrable (T i) volume 0 H)
    (hR : ∀ i, IntervalIntegrable (R i) volume 0 H)
    (hentry : ∀ i, |x 0 i - y 0 i| ≤ E₀)
    (href : ∀ t ∈ Icc 0 H, ∀ i, y t i = expConv ν (y 0 i) (R i) t)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ i,
      |x t i - expConv ν (x 0 i) (T i) t| ≤ 2 * b)
    (htarget : ∀ t ∈ Icc 0 H, ∀ i, |T i t - R i t| ≤ dT + L * ‖x t - y t‖) :
    ∀ t ∈ Icc 0 H, ‖x t - y t‖ ≤ E₀ + (dT + 4 * b) / (1 - L) := by
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hH) (hx.sub hy).norm
  let M := ‖x τ - y τ‖
  have hM : 0 ≤ M := norm_nonneg _
  have hmax' (t) (ht : t ∈ Icc 0 H) : ‖x t - y t‖ ≤ M := hmax ht
  let z := Real.exp (-ν * τ)
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
  have hc : M ≤ E₀ * z + (dT + L * M) * (1 - z) + 2 * b := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hsub : uIcc (0 : ℝ) τ ⊆ uIcc 0 H := by
      rw [uIcc_of_le hτ.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl hτ.2
    have hh := A881NativeBudgets.expConv_sharp_error hν hτ.1
      ((hT i).mono_set hsub) ((hR i).mono_set hsub) (hentry i)
      (fun s hs => (htarget s ⟨hs.1, hs.2.trans hτ.2⟩ i).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hmax' s ⟨hs.1, hs.2.trans hτ.2⟩) hL)))
    have hn := hnoise τ hτ i
    have ha := abs_sub_le (x τ i) (expConv ν (x 0 i) (T i) τ) (y τ i)
    rw [href τ hτ i] at ha
    change |x τ i - y τ i| ≤ _
    rw [href τ hτ i]
    calc
      _ ≤ 2 * b + (E₀ * Real.exp (-ν * τ) +
          (dT + L * M) * (1 - Real.exp (-ν * τ))) := ha.trans (add_le_add hn hh)
      _ = _ := by dsimp [z]; ring
  let B := (dT + 4 * b) / (1 - L)
  have hpos : 0 < 1 - L := sub_pos.mpr hL1
  have hB : 0 ≤ B := div_nonneg (by positivity) hpos.le
  have hBeq : B * (1 - L) = dT + 4 * b := div_mul_cancel₀ _ hpos.ne'
  have hcoef : 0 < 1 - L + L * z := by positivity
  have hupper : E₀ * z + dT * (1 - z) + 2 * b ≤
      (E₀ + B) * (1 - L + L * z) := by
    nlinarith [mul_nonneg hE (mul_nonneg hpos.le (sub_nonneg.mpr hz1)),
      mul_nonneg hB (mul_nonneg hL hz0), mul_nonneg hdT hz0]
  have hbound : M ≤ E₀ + B := by
    by_contra hh
    have hm := mul_lt_mul_of_pos_right (not_le.mp hh) hcoef
    nlinarith
  intro t ht
  exact (hmax' t ht).trans hbound

end
end MindFormal.A881AcquiredRoutes
