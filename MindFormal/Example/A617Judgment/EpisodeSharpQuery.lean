import MindFormal.Example.PageReductions.QueryWindow
set_option linter.style.header false

/-! The installed contraction argument retains its exact additive-noise
constant. This gives the printed live-read bill after a nonzero cut. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory PageReductions.Query
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem sharp_convolution_contract {ν L d b X H : ℝ} (hν : 0 < ν) (hL0 : 0 ≤ L) (hd0 : 0 ≤ d)
    (hL : L < 1) (hb : 0 ≤ b) (hH : 0 ≤ H) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (he : ∀ t ∈ Icc 0 H, φ t ≤ expConv ν X (fun r ↦ d + L * φ r) t + 2 * b) :
    ∀ t ∈ Icc 0 H, φ t ≤ X*Real.exp (-ν*(1-L)*t)+(d+2*b)/(1-L) := by
  let F := fun r ↦ d+L*φ r
  have hF : Continuous F := by unfold F; fun_prop
  let B := expConv ν X F
  have hd (t : ℝ) : HasDerivAt B (ν*(F t-B t)) t := expConv_hasDerivAt_continuous hF ν X t
  have hG := ae_gronwall (φ := B) (m := fun _ ↦ 0) (δ := X)
    (μ := ν*(L-1)) (c := ν*(d+2*L*b)) hH
    (expConv_integral hH (hF.intervalIntegrable 0 H)).1 intervalIntegrable_const
    (fun _ _ ↦ le_rfl) (by rw [show B 0 = X from expConv_zero _ _ _])
    (Filter.Eventually.of_forall fun t ht _ ↦ by
      rw [(hd t).deriv]
      have hh := mul_le_mul_of_nonneg_left (he t ⟨ht.1.le,ht.2.le⟩) hL0
      dsimp only [F]
      nlinarith [mul_le_mul_of_nonneg_left hh hν.le])
  intro t ht
  have hh := hG t ht
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hh
  have hn : ν*(L-1) ≠ 0 := mul_ne_zero hν.ne' (sub_ne_zero.mpr hL.ne)
  rw [gronwallBound_of_K_ne_0 hn] at hh
  dsimp only at hh
  have hex : Real.exp (ν*(L-1)*t) = Real.exp (-ν*(1-L)*t) := by congr 1; ring
  rw [hex] at hh
  have hden : 0 < 1-L := by linarith
  have hcoeff : d+2*L*b ≥ 0 := by positivity
  have hp : 0 < Real.exp (-ν*(1-L)*t) := Real.exp_pos _
  have hq : 0 ≤ (d+2*L*b)/(1-L)*Real.exp (-ν*(1-L)*t) := by positivity
  have hid : ν*(d+2*L*b)/(ν*(L-1))*(Real.exp (-ν*(1-L)*t)-1) =
      (d+2*L*b)/(1-L)*(1-Real.exp (-ν*(1-L)*t)) := by
        field_simp [hν.ne', sub_ne_zero.mpr hL.ne, hden.ne']
        ring
  rw [hid] at hh
  have he' := he t ht
  have hdiv : (d+2*L*b)/(1-L)+2*b ≤ (d+2*b)/(1-L) := by
    apply (le_div_iff₀ hden).mpr
    field_simp
    nlinarith
  linarith


theorem sharp_query_enclosure (R : PhysicalGlobalData N n T Λ)
    {a h d L b X : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hL0 : 0 ≤ L) (hL : L < 1) (hb : 0 ≤ b) (hX : 0 ≤ X) (y : Fin N → ℝ)
    (hstart : ∀ i, |mindActivity (R.state a) i - y i| ≤ X)
    (hnoise : ∀ r ∈ Icc a (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ r ∈ Ioc a (a + h), ∀ i,
      |R.target i r - y i| ≤ d + L * ‖fun j ↦ mindActivity (R.state r) j - y j‖) :
    ∀ t ∈ Icc 0 h, ∀ i,
      |mindActivity (R.state (a+t)) i-y i| ≤
        X*Real.exp (-R.data.activity.ν*(1-L)*t)+(d+2*b)/(1-L) := by
  let φ := fun r ↦ ‖fun j ↦ mindActivity (R.state (a+r)) j-y j‖
  have hφ : Continuous φ := by unfold φ mindActivity; fun_prop
  have he : ∀ t ∈ Icc 0 h, φ t ≤
      expConv R.data.activity.ν X (fun r ↦ d+L*φ r) t+2*b := by
    intro t ht
    have hF : Continuous fun r ↦ d+L*φ r := by fun_prop
    have hnon : 0 ≤ expConv R.data.activity.ν X (fun r ↦ d+L*φ r) t := by
      unfold expConv
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hX
        (mul_nonneg R.data.activity.ν_pos.le (intervalIntegral.integral_nonneg ht.1
          fun r _ ↦ mul_nonneg (Real.exp_pos _).le (add_nonneg hd (mul_nonneg hL0 (norm_nonneg
            _))))))
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hnon (by positivity))).mpr
    intro i
    have hsub : uIcc a (a+t) ⊆ uIcc 0 (a+t) := by
      rw [uIcc_of_le (le_add_of_nonneg_right ht.1), uIcc_of_le (add_nonneg ha ht.1)]
      exact Icc_subset_Icc ha le_rfl
    have hfi : IntervalIntegrable (fun r ↦ R.target i (a+r)) volume 0 t := by
      have hi := ((R.target_integrable i (add_nonneg ha ht.1)).mono_set hsub).comp_add_left a
      simpa only [sub_self, add_sub_cancel_left] using hi
    have hc := convolution_enclosure R.data.activity.ν_pos ht.1 _ _ hfi
      (hF.intervalIntegrable _ _) (hstart i) (by
        filter_upwards [show ∀ᵐ r : ℝ ∂volume, r ≠ 0 by simp [ae_iff]] with r hr hrs
        exact htarget (a+r) ⟨by have hp : 0 < r := lt_of_le_of_ne hrs.1 hr.symm; linarith,
          by linarith [hrs.2,ht.2]⟩ i)
    have hn := activity_convolution_from R i ha hh hb (fun r hr ↦ hnoise r hr i) t ht
    change |mindActivity (R.state (a+t)) i-y i| ≤ _
    exact (abs_sub_le _ (expConv R.data.activity.ν (mindActivity (R.state a) i)
      (fun r ↦ R.target i (a+r)) t) _).trans (by linarith)
  have hc := sharp_convolution_contract R.data.activity.ν_pos hL0 hd hL hb hh φ hφ he
  intro t ht i
  exact (show |mindActivity (R.state (a+t)) i-y i| ≤ φ t from
    by simpa only [Real.norm_eq_abs] using
      norm_le_pi_norm (fun j ↦ mindActivity (R.state (a+t)) j-y j) i).trans (hc t ht)


end
end MindFormal.A617Judgment.EpisodeFamily
