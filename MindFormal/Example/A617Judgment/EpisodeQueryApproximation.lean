import MindFormal.Example.A617Judgment.EpisodeQuerySize
set_option linter.style.header false

/-! The second Volterra iterate has the exact time-dependent N4 remainder.
The fixed path is constructed by the existing frozen-query theorem at use. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes
variable {N : ℕ}

theorem volterra_second_error {ν H L a : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (hL0 : 0 ≤ L) (hL : L < 1) (ha : 0 ≤ a)
    (F : (Fin N → ℝ) → Fin N → ℝ) (hF : Continuous F)
    (hF0 : ‖F 0‖ ≤ a) (hlip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (x : C(ℝ, Fin N → ℝ))
    (hx : ∀ t ∈ Icc 0 H, ∀ i, x t i = expConv ν 0 (fun s ↦ F (x s) i) t) :
    let y1 : ℝ → Fin N → ℝ := fun t i ↦ expConv ν 0 (fun _ ↦ F 0 i) t
    ∀ t ∈ Icc 0 H,
      ‖x t-(fun i ↦ expConv ν 0 (fun s ↦ F (y1 s) i) t)‖ ≤
        a*L^2/(1-L)*thirdTail ν t := by
  intro y1
  let K := a/(1-L)
  have hK : 0 ≤ K := div_nonneg ha (sub_pos.mpr hL).le
  have hxsize := volterra_size hν hH hL0 hL ha F hF hF0 hlip x hx
  have hy1 : Continuous y1 := continuous_pi fun i ↦
    PageReductions.Query.convolution_continuous ν 0 continuous_const
  have h1 (t : ℝ) (ht : t ∈ Icc 0 H) :
      ‖x t-y1 t‖ ≤ (L*K)*secondTail ν t := by
    apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg hL0 hK) (secondTail_nonneg hν.le ht.1))).mpr
    intro i
    have hfi : Continuous (fun s ↦ F (x s) i) :=
      (continuous_apply i).comp (hF.comp x.continuous)
    have hEi : Continuous (fun s ↦ (L*K)*firstTail ν s) := by unfold firstTail; fun_prop
    have he (s : ℝ) (hs : s ∈ Icc 0 t) :
        |F (x s) i-F 0 i| ≤ (L*K)*firstTail ν s := by
      have hh := (norm_le_pi_norm (F (x s)-F 0) i).trans (hlip (x s) 0)
      simp only [Real.norm_eq_abs,Pi.sub_apply,sub_zero] at hh
      have hd := mul_le_mul_of_nonneg_left (hxsize s ⟨hs.1,hs.2.trans ht.2⟩) hL0
      exact hh.trans (by simpa only [K,mul_assoc] using hd)
    have hh := convolution_error_envelope hν ht.1 _ _ _
      (hfi.intervalIntegrable _ _) intervalIntegrable_const (hEi.intervalIntegrable _ _) he
    rw [expConv_zero_mul,expConv_firstTail] at hh
    simpa only [Real.norm_eq_abs,Pi.sub_apply,hx t ht i] using hh
  intro t ht
  have hC : 0 ≤ L*(L*K) := mul_nonneg hL0 (mul_nonneg hL0 hK)
  have hnorm : ‖x t-(fun i ↦ expConv ν 0 (fun s ↦ F (y1 s) i) t)‖ ≤
      (L*(L*K))*thirdTail ν t := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (thirdTail_nonneg hν.le ht.1))).mpr
    intro i
    have hfi : Continuous (fun s ↦ F (x s) i) :=
      (continuous_apply i).comp (hF.comp x.continuous)
    have hgi : Continuous (fun s ↦ F (y1 s) i) :=
      (continuous_apply i).comp (hF.comp hy1)
    have hEi : Continuous (fun s ↦ (L*(L*K))*secondTail ν s) := by
      unfold secondTail
      fun_prop
    have he (s : ℝ) (hs : s ∈ Icc 0 t) :
        |F (x s) i-F (y1 s) i| ≤ (L*(L*K))*secondTail ν s := by
      have hh := (norm_le_pi_norm (F (x s)-F (y1 s)) i).trans (hlip (x s) (y1 s))
      simp only [Real.norm_eq_abs,Pi.sub_apply] at hh
      exact hh.trans (by simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left (h1 s ⟨hs.1,hs.2.trans ht.2⟩) hL0))
    have hh := convolution_error_envelope hν ht.1 _ _ _
      (hfi.intervalIntegrable _ _) (hgi.intervalIntegrable _ _) (hEi.intervalIntegrable _ _) he
    rw [expConv_zero_mul,expConv_secondTail] at hh
    simpa only [Real.norm_eq_abs,Pi.sub_apply,hx t ht i] using hh
  convert hnorm using 1
  dsimp only [K]
  ring

end
end MindFormal.A617Judgment.EpisodeFamily
