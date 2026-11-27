import MindFormal.Equations.A881MovingReturn.MovingRest
import MindFormal.Equations.A881MovingReturn.TwoStage
import MindFormal.Run.A881MovingReturn.MovingRead
set_option linter.style.header false

namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory A881AcquiredRoutes
variable {N n : ℕ} {T : Type*} [Fintype T]

/-- R12a is derived by subtracting the absolutely continuous rest's
integral equation from the actual moving-input frozen comparison. -/
theorem moving_root_lag (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1) {H δ D : ℝ} (R : FrozenQuery p G H)
    (hH : 0 ≤ H) (hδ : 0 < δ) (hD : 0 ≤ D)
    (he : AbsolutelyContinuousOnInterval R.e 0 H) (e' : ℝ → Fin N → ℝ)
    (hd : ∀ᵐ t ∂volume, t ∈ uIcc 0 H → HasDerivAt R.e (e' t) t ∧
      ‖e' t‖ ≤ p.σ * δ * D * Real.exp (-δ * t)) :
    ∀ t ∈ Icc 0 H, ‖R.y t - rest p G hL (R.e t)‖ ≤
      lag (p.ν * (1 - bankL p G)) δ ‖R.y 0 - rest p G hL (R.e 0)‖
        ((N + 1) * δ * D / (1 - bankL p G)) t := by
  let r := fun t => rest p G hL (R.e t)
  let L := bankL p G
  let C := (N + 1) * δ * D / (1 - L)
  let φ := fun t => ‖R.y t - r t‖
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg (by positivity) hδ.le) hD)
    (sub_pos.mpr hL).le
  have hr : ContinuousOn r (Icc 0 H) :=
    (rest_lipschitz p G hL).continuous.comp_continuousOn
      (by simpa only [uIcc_of_le hH] using he.continuousOn)
  have hφ : ContinuousOn φ (Icc 0 H) := (R.y.continuous.continuousOn.sub hr).norm
  have hV : ContinuousOn (fun t => L * φ t + C / p.ν * Real.exp (-δ * t)) (Icc 0 H) :=
    (hφ.const_mul L).add (by fun_prop :
      Continuous (fun t : ℝ => C / p.ν * Real.exp (-δ * t))).continuousOn
  have hineq (t : ℝ) (ht : t ∈ Icc 0 H) :
      φ t ≤ expConv p.ν ‖R.y 0 - r 0‖ (fun s => L * φ s + C / p.ν * Real.exp (-δ * s)) t := by
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl ht.2
    have hVi : IntervalIntegrable (fun s => L * φ s + C / p.ν * Real.exp (-δ * s)) volume 0 t :=
      (hV.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hnn : 0 ≤ expConv p.ν ‖R.y 0 - r 0‖
        (fun s => L * φ s + C / p.ν * Real.exp (-δ * s)) t := by
      rw [expConv_eq]
      apply add_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      apply mul_nonneg p.ν_pos.le
      apply intervalIntegral.integral_nonneg ht.1
      intro s _
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg
        (mul_nonneg (bankL_nonnegative p G) (norm_nonneg _))
        (mul_nonneg (div_nonneg hC p.ν_pos.le) (Real.exp_pos _).le))
    apply (pi_norm_le_iff_of_nonneg hnn).mpr
    intro i
    have hri := (moving_rest_ac p G hL he i).mono hsub
    have hriI : IntervalIntegrable (fun s => r s i) volume 0 t :=
      hri.continuousOn.intervalIntegrable
    have hder := moving_rest_derivative p G hL he hd i
    have hc := convolution_envelope_ae p.ν_pos ht.1 ((R.target_integrable i).mono_set hsub)
      (hriI.add (hri.intervalIntegrable_deriv.div_const p.ν)) hVi
      (norm_le_pi_norm (R.y 0 - r 0) i) (by
        filter_upwards [hder] with s hs hst
        have hsH : s ∈ uIcc 0 H := by
          rw [uIcc_of_le hH]; exact ⟨hst.1, hst.2.trans ht.2⟩
        have hb := hs hsH
        have hcontract := queryTarget_contraction (g := p.g) p.σ_pos (norm_nonneg (R.y s - r s))
          G (R.e s) (R.y s) (r s) (fun j => norm_le_pi_norm (R.y s - r s) j) i
        have hroot := congrFun (rest_equation p G hL (R.e s)) i
        rw [hroot] at hcontract
        calc
          _ ≤ |queryTarget p.σ p.g G (R.e s) (R.y s) i - r s i| +
              |deriv (fun u => r u i) s| / p.ν := by
            have hh := abs_sub_le (queryTarget p.σ p.g G (R.e s) (R.y s) i) (r s i)
              (r s i + deriv (fun u => r u i) s / p.ν)
            have heq : r s i - (r s i + deriv (fun u => r u i) s / p.ν) =
                -(deriv (fun u => r u i) s / p.ν) := by ring
            simpa only [heq, abs_neg, abs_div, abs_of_pos p.ν_pos] using hh
          _ ≤ L * φ s + (C * Real.exp (-δ * s)) / p.ν :=
            add_le_add hcontract (div_le_div_of_nonneg_right hb p.ν_pos.le)
          _ = L * φ s + C / p.ν * Real.exp (-δ * s) := by ring)
    rw [← R.convolution t ht i, ← ac_reference_convolution p.ν_pos hri] at hc
    exact hc
  have hh := contractive_fading_bound_on p.ν_pos (bankL_nonnegative p G) hL hH hφ hineq
  intro t ht
  have heq : p.ν * (C / p.ν) = C := by field_simp [p.ν_pos.ne']
  simpa only [heq] using hh t ht

end
end MindFormal.A881MovingReturn
