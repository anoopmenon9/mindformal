import MindFormal.Example.A617Judgment.EpisodeQueryRest
import MindFormal.Example.PageReductions.QueryWindow
set_option linter.style.header false

/-! A continuing native path compared with a continuous convolution of a
locally integrable physical calendar. Only the forcing changes at a cut;
the entering activity and original innovation differences are retained. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem native_forcing_enclosure (R : PhysicalGlobalData N n T Λ)
    {a h L d b X : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hL0 : 0 ≤ L) (hL : L < 1)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hX : 0 ≤ X)
    (v : ℝ → Fin N → ℝ)
    (hv : ∀ i, ∀ t ∈ Icc 0 h, IntervalIntegrable (fun r ↦ v r i) volume 0 t)
    (y : C(ℝ, Fin N → ℝ))
    (hy : ∀ t ∈ Icc 0 h, ∀ i,
      y t i = expConv R.data.activity.ν 0 (fun s ↦ v s i) t)
    (hstart : ∀ i, |mindActivity (R.state a) i| ≤ X)
    (hnoise : ∀ r ∈ Icc a (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ r ∈ Ioc 0 h, ∀ i,
      |R.target i (a + r) - v r i| ≤
        d + L * ‖fun j ↦ mindActivity (R.state (a + r)) j - y r j‖) :
    ∀ t ∈ Icc 0 h, ∀ i,
      |mindActivity (R.state (a+t)) i-y t i| ≤ (X+d+2*b)/(1-L) := by
  let φ := fun r ↦ ‖fun j ↦ mindActivity (R.state (a+r)) j-y r j‖
  have hφ : Continuous φ := by unfold φ mindActivity; fun_prop
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hh)
    hφ.continuousOn
  let M := φ s
  have hM : 0 ≤ M := norm_nonneg _
  have hD : 0 ≤ d+L*M := add_nonneg hd (mul_nonneg hL0 hM)
  have hcoord (t : ℝ) (ht : t ∈ Icc 0 h) (i : Fin N) :
      |mindActivity (R.state (a+t)) i-y t i| ≤ X+d+L*M+2*b := by
    have hsub : uIcc a (a+t) ⊆ uIcc 0 (a+t) := by
      rw [uIcc_of_le (le_add_of_nonneg_right ht.1),uIcc_of_le (add_nonneg ha ht.1)]
      exact Icc_subset_Icc ha le_rfl
    have hfi : IntervalIntegrable (fun r ↦ R.target i (a+r)) volume 0 t := by
      have hi := ((R.target_integrable i (add_nonneg ha ht.1)).mono_set hsub).comp_add_left a
      simpa only [sub_self,add_sub_cancel_left] using hi
    have hgi : IntervalIntegrable (fun r ↦ v r i) volume 0 t :=
      hv i t ht
    have he := PageReductions.convolution_uniform_le R.data.activity.ν_pos ht.1 hD hfi hgi
      (by
        filter_upwards [show ∀ᵐ r : ℝ ∂volume, r ≠ 0 by simp [ae_iff]] with r hr hrs
        have hrt : r ∈ Icc 0 h := ⟨hrs.1,hrs.2.trans ht.2⟩
        exact (htarget r ⟨lt_of_le_of_ne hrs.1 hr.symm,hrt.2⟩ i).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmax hrt) hL0)))
    have hi : |expConv R.data.activity.ν (mindActivity (R.state a) i)
        (fun r ↦ R.target i (a+r)) t-
        expConv R.data.activity.ν 0 (fun r ↦ R.target i (a+r)) t| ≤ X := by
      unfold expConv
      rw [show Real.exp (-R.data.activity.ν*t)*
          (mindActivity (R.state a) i+R.data.activity.ν*
            ∫ r in (0:ℝ)..t, Real.exp (R.data.activity.ν*r)*R.target i (a+r))-
          Real.exp (-R.data.activity.ν*t)*
          (0+R.data.activity.ν*∫ r in (0:ℝ)..t,
            Real.exp (R.data.activity.ν*r)*R.target i (a+r)) =
          Real.exp (-R.data.activity.ν*t)*mindActivity (R.state a) i by ring]
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hstart i) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left hX (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr R.data.activity.ν_pos.le) ht.1)))
    have hn := activity_convolution_from R i ha hh hb (fun r hr ↦ hnoise r hr i) t ht
    rw [hy t ht i]
    have htri := abs_sub_le (mindActivity (R.state (a+t)) i)
      (expConv R.data.activity.ν (mindActivity (R.state a) i)
        (fun r ↦ R.target i (a+r)) t)
      (expConv R.data.activity.ν 0 (fun r ↦ v r i) t)
    have htri' := abs_sub_le
      (expConv R.data.activity.ν (mindActivity (R.state a) i)
        (fun r ↦ R.target i (a+r)) t)
      (expConv R.data.activity.ν 0 (fun r ↦ R.target i (a+r)) t)
      (expConv R.data.activity.ν 0 (fun r ↦ v r i) t)
    linarith
  have hm : M ≤ X+d+L*M+2*b := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ X+d+L*M+2*b)).mpr
    intro i
    simpa only [Real.norm_eq_abs] using hcoord s hs i
  have hbound : X+d+L*M+2*b ≤ (X+d+2*b)/(1-L) := by
    apply (le_div_iff₀ (sub_pos.mpr hL)).mpr
    nlinarith [mul_nonneg hL0 (show 0 ≤ X+d+2*b-(1-L)*M by nlinarith)]
  intro t ht i
  exact (hcoord t ht i).trans hbound

end
end MindFormal.A617Judgment.EpisodeFamily
