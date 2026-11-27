import MindFormal.Example.A617Judgment.EpisodeActivity
import MindFormal.Example.PageReductions.QueryWindow
set_option linter.style.header false

/-! The blank's sharper zero-forcing contraction keeps its printed
2b/(1-L0) allowance, and its coefficient includes every signed relation. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped BigOperators
variable {N : ℕ}

theorem blank_target_bound (P : Parameters) {K : ℝ} (hK : 0 ≤ K)
    (z : MindState (Fin N) 1 Unit Unit)
    (hW : ∀ i j, |mindRelation z i j| ≤ K) (i : Fin N) :
    normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift) 0 0 z) i ≤
        (N*K/P.activity.σ)*‖mindActivity z‖ := by
  let J := assembledInputs (canonicalPresenceData (mind P).drift) 0 0 z
  have hσ := P.activity.σ_pos
  have hJ (j : Fin N) : 0 ≤ J j := le_max_right _ _
  have hD : 0 ≤ (N : ℝ)*K*‖mindActivity z‖ := by positivity
  have hj : J i ≤ N*K*‖mindActivity z‖ := by
    have hp := PageReductions.Flat.prediction_bound z (fun k ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (mindActivity z) k) i (hW i)
    change max (0+(1/8)*0+0*mindTrace z i ()+
      ∑ k, mindRelation z i k*mindActivity z k) 0 ≤ _
    simp only [mul_zero,zero_mul,add_zero,zero_add]
    exact max_le ((le_abs_self _).trans hp) hD
  have hσp : P.activity.σ ≤ pool P.activity.σ J :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hJ j)
  change max (J i/pool P.activity.σ J-P.activity.g) 0 ≤ _
  apply max_le
  · calc
      _ ≤ J i/pool P.activity.σ J := sub_le_self _ P.activity.g_pos.le
      _ ≤ J i/P.activity.σ := div_le_div_of_nonneg_left (hJ i) P.activity.σ_pos hσp
      _ ≤ (N*K*‖mindActivity z‖)/P.activity.σ :=
        div_le_div_of_nonneg_right hj P.activity.σ_pos.le
      _ = _ := by ring
  · positivity

theorem convolution_zero_forcing {ν L b X H : ℝ} (hν : 0 < ν) (hL0 : 0 ≤ L)
    (hL : L < 1) (hb : 0 ≤ b) (hH : 0 ≤ H) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (he : ∀ t ∈ Icc 0 H, φ t ≤ expConv ν X (fun r ↦ L * φ r) t + 2 * b) :
    ∀ t ∈ Icc 0 H, φ t ≤ X*Real.exp (-ν*(1-L)*t)+2*b/(1-L) := by
  let ψ := fun r ↦ φ r-2*b
  have hψ : Continuous ψ := by fun_prop
  have hi (t : ℝ) (ht : t ∈ Icc 0 H) :
      ψ t ≤ expConv ν X (fun r ↦ 2*L*b+L*ψ r) t+2*0 := by
    have hfun : (fun r ↦ 2*L*b+L*ψ r) = fun r ↦ L*φ r := by
      funext r
      dsimp only [ψ]
      ring
    rw [hfun]
    dsimp only [ψ]
    linarith [he t ht]
  have hc := convolution_contract hν hL0 (by positivity : 0 ≤ 2*L*b) hL
    (le_rfl : (0 : ℝ) ≤ 0) hH ψ hψ hi
  intro t ht
  have hh := hc t ht
  have heq : (2*L*b+4*0)/(1-L)+2*b = 2*b/(1-L) := by
    field_simp [(sub_pos.mpr hL).ne']
    ring
  dsimp only [ψ] at hh
  linarith

theorem native_blank_enclosure (P : Parameters) (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (mind P).drift)
    {a h b X K : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hb : 0 ≤ b) (hX : 0 ≤ X)
    (hK : 0 ≤ K) (hL : N * K / P.activity.σ < 1)
    (hstart : ∀ i, |mindActivity (R.state a) i| ≤ X)
    (hnoise : ∀ r ∈ Icc a (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (hu : ∀ r ∈ Ioc a (a + h), R.input r = 0)
    (hq : ∀ r ∈ Ioc a (a + h), R.pulse r = 0)
    (hW : ∀ r ∈ Icc a (a + h), ∀ i j, |mindRelation (R.state r) i j| ≤ K) :
    ∀ t ∈ Icc 0 h, ∀ i,
      |mindActivity (R.state (a+t)) i| ≤
        X*Real.exp (-P.activity.ν*(1-N*K/P.activity.σ)*t)+2*b/(1-N*K/P.activity.σ) := by
  let L := (N : ℝ)*K/P.activity.σ
  have hσ := P.activity.σ_pos
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  let φ := fun r ↦ ‖mindActivity (R.state (a+r))‖
  have hφ : Continuous φ := by unfold φ mindActivity; fun_prop
  have he : ∀ t ∈ Icc 0 h, φ t ≤ expConv P.activity.ν X (fun r ↦ L*φ r) t+2*b := by
    intro t ht
    have hF : Continuous (fun r ↦ L*φ r) := by fun_prop
    have hnon : 0 ≤ expConv P.activity.ν X (fun r ↦ L*φ r) t := by
      unfold expConv
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hX
        (mul_nonneg P.activity.ν_pos.le (intervalIntegral.integral_nonneg ht.1
          fun r _ ↦ mul_nonneg (Real.exp_pos _).le (mul_nonneg hL0 (norm_nonneg _)))))
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hnon (by positivity))).mpr
    intro i
    have hsub : uIcc a (a+t) ⊆ uIcc 0 (a+t) := by
      rw [uIcc_of_le (le_add_of_nonneg_right ht.1),uIcc_of_le (add_nonneg ha ht.1)]
      exact Icc_subset_Icc ha le_rfl
    have hfi : IntervalIntegrable (fun r ↦ R.target i (a+r)) volume 0 t := by
      have hi := ((R.target_integrable i (add_nonneg ha ht.1)).mono_set hsub).comp_add_left a
      simpa only [sub_self,add_sub_cancel_left] using hi
    have hc := convolution_enclosure (x := mindActivity (R.state a) i) (c := 0) (X := X)
      P.activity.ν_pos ht.1 _ _ hfi
      (hF.intervalIntegrable _ _) (by simpa only [sub_zero] using hstart i) (by
        filter_upwards [show ∀ᵐ r : ℝ ∂volume, r ≠ 0 by simp [ae_iff]] with r hr hrs
        have har : a+r ∈ Ioc a (a+h) :=
          ⟨by have hp := lt_of_le_of_ne hrs.1 hr.symm; linarith,by linarith [hrs.2,ht.2]⟩
        rw [sub_zero,abs_of_nonneg (R.target_bounds i (a+r)).1]
        unfold PhysicalGlobalData.target
        rw [hu (a+r) har,hq (a+r) har,hd]
        exact blank_target_bound P hK _
          (hW (a+r) ⟨har.1.le,har.2⟩) i)
    have hn := activity_convolution_from R i ha hh hb (fun r hr ↦ hnoise r hr i) t ht
    have hν : R.data.activity.ν = P.activity.ν := by rw [hd]; rfl
    rw [hν] at hn
    simp only [sub_zero] at hc
    change ‖mindActivity (R.state (a+t)) i‖ ≤ _
    rw [Real.norm_eq_abs]
    have htri := abs_sub_le (mindActivity (R.state (a+t)) i)
      (expConv P.activity.ν (mindActivity (R.state a) i) (fun r ↦ R.target i (a+r)) t) 0
    simp only [sub_zero] at htri
    linarith
  have hc := convolution_zero_forcing P.activity.ν_pos hL0 hL hb hh φ hφ he
  intro t ht i
  exact (show |mindActivity (R.state (a+t)) i| ≤ φ t from by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (mindActivity (R.state (a+t))) i).trans
      (hc t ht)

end
end MindFormal.A617Judgment.EpisodeFamily
