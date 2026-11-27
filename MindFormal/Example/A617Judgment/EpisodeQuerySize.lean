import MindFormal.Example.PageReductions.FrozenQuery
import MindFormal.Tools.A617Judgment.EpisodeQueryKernels
set_option linter.style.header false

/-! A finite-horizon size estimate for the actual Volterra comparison. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes
variable {N : ℕ}

theorem volterra_size {ν H L a : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (hL0 : 0 ≤ L) (hL : L < 1) (ha : 0 ≤ a)
    (F : (Fin N → ℝ) → Fin N → ℝ) (hF : Continuous F)
    (hF0 : ‖F 0‖ ≤ a) (hlip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (x : C(ℝ, Fin N → ℝ))
    (hx : ∀ t ∈ Icc 0 H, ∀ i, x t i = expConv ν 0 (fun s ↦ F (x s) i) t) :
    ∀ t ∈ Icc 0 H, ‖x t‖ ≤ a/(1-L)*firstTail ν t := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hH) x.continuous.norm.continuousOn
  let M := ‖x u‖
  let D := a+L*M
  have hD : 0 ≤ D := add_nonneg ha (mul_nonneg hL0 (norm_nonneg _))
  have hf (s : ℝ) (hs : s ∈ Icc 0 H) : ‖F (x s)‖ ≤ D := by
    have hn : ‖F (x s)‖ ≤ ‖F (x s)-F 0‖+‖F 0‖ := norm_le_norm_sub_add _ _
    have hd := hlip (x s) 0
    simp only [sub_zero] at hd
    exact hn.trans ((add_le_add hd hF0).trans (by
      dsimp only [D,M]
      nlinarith [mul_le_mul_of_nonneg_left (hmax hs) hL0]))
  have ht_bound (t : ℝ) (ht : t ∈ Icc 0 H) : ‖x t‖ ≤ firstTail ν t*D := by
    apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg (firstTail_nonneg hν.le ht.1) hD)).mpr
    intro i
    have hi : IntervalIntegrable (fun s ↦ F (x s) i) volume 0 t :=
      ((continuous_apply i).comp (hF.comp x.continuous)).intervalIntegrable _ _
    have hh := PageReductions.convolution_uniform hν ht.1 hi
      (intervalIntegrable_const (c := (0 : ℝ))) (Filter.Eventually.of_forall fun s hs ↦ by
        simpa only [sub_zero,Real.norm_eq_abs] using
          (norm_le_pi_norm (F (x s)) i).trans (hf s ⟨hs.1,hs.2.trans ht.2⟩))
    have hz : expConv ν 0 (fun _ ↦ (0 : ℝ)) t = 0 := by simp [expConv]
    rw [← hx t ht i,hz,sub_zero] at hh
    simpa only [Real.norm_eq_abs,firstTail] using hh
  have hM : M ≤ a/(1-L) := by
    have hh := (ht_bound u hu).trans
      (mul_le_mul_of_nonneg_right (firstTail_le_one ν u) hD)
    apply (le_div_iff₀ (sub_pos.mpr hL)).mpr
    dsimp only [M,D] at *
    nlinarith
  have hident : a/(1-L)*(1-L) = a := div_mul_cancel₀ a (sub_pos.mpr hL).ne'
  have hd : D ≤ a/(1-L) := by
    have hh := mul_le_mul_of_nonneg_left hM hL0
    dsimp only [D]
    nlinarith
  intro t ht
  simpa only [mul_comm] using (ht_bound t ht).trans
    (mul_le_mul_of_nonneg_left hd (firstTail_nonneg hν.le ht.1))

end
end MindFormal.A617Judgment.EpisodeFamily
