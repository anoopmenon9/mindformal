import MindFormal.Tools.A617Settling.BlockVariation
set_option linter.style.header false

/-! Multiplication of a continuous-noise equation by an absolutely
continuous factor. The identity is pathwise and contains no stochastic
integral. An adapted Itô identification can therefore be made separately. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

theorem ac_of_continuous_within_derivative (T : ℝ≥0) (w v : ℝ → ℝ)
    (hv : ContinuousOn v (Icc 0 (T : ℝ)))
    (hd : ∀ x ∈ Icc 0 (T : ℝ), HasDerivWithinAt w (v x) (Ici 0) x) :
    AbsolutelyContinuousOnInterval w 0 T := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hL : LipschitzOnWith ⟨max C 0, le_max_right _ _⟩ w (Icc 0 (T : ℝ)) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx ↦ (hd x hx).mono Icc_subset_Ici_self) (fun x hx ↦ by
        change ‖v x‖ ≤ max C 0
        exact (hC x hx).trans (le_max_left _ _))
  exact (show LipschitzOnWith _ w (uIcc (0 : ℝ) T) by
    simpa only [uIcc_of_le T.coe_nonneg] using hL).absolutelyContinuousOnInterval

theorem product_equation (T : ℝ≥0) (w v β Z N : ℝ → ℝ)
    (hw : AbsolutelyContinuousOnInterval w 0 T)
    (hv : IntervalIntegrable v volume 0 T)
    (hd : ∀ᵐ s, s ∈ uIcc (0 : ℝ) T → HasDerivAt w (v s) s)
    (hβ : IntervalIntegrable β volume 0 T) (hZ : Continuous Z) (hN : Continuous N)
    (heq : ∀ t ∈ Icc (0 : ℝ) T,
      Z t = Z 0 + (∫ s in (0 : ℝ)..t, β s) + (N t - N 0)) :
    w T * Z T - w 0 * Z 0 =
      (∫ s in (0 : ℝ)..(T : ℝ), w s * β s + v s * Z s) +
      w T * (N T - N 0) -
      ∫ s in (0 : ℝ)..(T : ℝ), v s * (N s - N 0) := by
  let F := fun t ↦ Z 0 + ∫ s in (0 : ℝ)..t, β s
  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    ((LipschitzWith.const (Z 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hβ.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hFd : ∀ᵐ s, s ∈ uIcc (0 : ℝ) T → HasDerivAt F (β s) s := by
    filter_upwards [hβ.ae_hasDerivAt_integral] with s hs hst
    exact (hs hst 0 (by simp)).const_add _
  have hp := hw.integral_deriv_mul_eq_sub hF
  have hi : (∫ s in (0 : ℝ)..(T : ℝ), deriv w s * F s + w s * deriv F s) =
      ∫ s in (0 : ℝ)..(T : ℝ),
        (w s * β s + v s * Z s) - v s * (N s - N 0) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd, hFd] with s hs hFs hst
    have hs' : s ∈ Icc (0 : ℝ) T :=
      uIcc_of_le T.coe_nonneg ▸ uIoc_subset_uIcc hst
    rw [(hs (uIoc_subset_uIcc hst)).deriv, (hFs (uIoc_subset_uIcc hst)).deriv]
    have he := heq s hs'
    change Z s = F s + (N s - N 0) at he
    rw [he]
    ring
  have hI := (hβ.continuousOn_mul hw.continuousOn).add
    (hv.mul_continuousOn hZ.continuousOn)
  have hNI : IntervalIntegrable (fun s ↦ v s * (N s - N 0)) volume 0 T :=
    hv.mul_continuousOn (hN.sub continuous_const).continuousOn
  rw [hi, intervalIntegral.integral_sub hI hNI] at hp
  have hF0 : F 0 = Z 0 := by simp [F]
  have hFT := heq T ⟨T.coe_nonneg, le_rfl⟩
  change Z T = F T + (N T - N 0) at hFT
  rw [hF0] at hp
  rw [hFT]
  nlinarith only [hp]

end
end MindFormal.A617Settling
