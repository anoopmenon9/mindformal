import MindFormal.Tools.ReceiptTiming.TubeAE

set_option linter.style.header false

namespace MindFormal.A617Choice
noncomputable section
open Set MeasureTheory

/-- Stopped zero-floor comparison with a common additive innovation.
The nonnegative L1 discrepancy includes input changes, unmatched pulse
intervals and returned-input/event effects. No uniform-in-time replacement
of that integrated bill is made. -/
theorem reflected_input_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (s₀ r₀ : I → ℝ) (w x y : C(HorizonTime H, I → ℝ))
    (T : HorizonTime H) (e : ℝ → ℝ) (he : IntervalIntegrable e volume 0 H)
    {L E₀ JH : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E₀) (hJ : 0 ≤ JH)
    (initial : ‖s₀ - r₀‖ ≤ E₀)
    (enonneg : ∀ᵐ s : ℝ, s ∈ Icc 0 H → 0 ≤ e s)
    (bill : (∫ s in (0 : ℝ)..H, e s) ≤ JH)
    (hfg : ∀ᵐ s : ℝ, ∀ hs : s ∈ Icc 0 H,
      (⟨s, hs⟩ : HorizonTime H) ≤ T →
      ‖f s - g s‖ ≤ L * ‖x ⟨s, hs⟩ - y ⟨s, hs⟩‖ + e s)
    (hx : reflectedForcing hH reflect f hf s₀ w = x)
    (hy : reflectedForcing hH reflect g hg r₀ w = y) :
    ∀ t, t ≤ T → ‖x t - y t‖ ≤
      2 * (E₀ + JH) * Real.exp (2 * L * H) := by
  let R := runningPathNorm (x - y)
  let D : ℝ → ℝ := R.IccExtend hH
  have hDc : Continuous D := (R.IccExtend hH).continuous
  have hDe (t : HorizonTime H) : D t = R t := Set.IccExtend_val hH R t
  have hDn : ∀ s ∈ Icc 0 H, 0 ≤ D s := by
    intro s hs
    rw [hDe ⟨s, hs⟩]
    exact (runningPathNorm_ge (x - y) _ _ le_rfl).1
  have hfi (r : HorizonTime H) : IntervalIntegrable (fun t ↦ f t - g t) volume 0 r :=
    (hf.sub hg).mono_set (by
      rw [uIcc_of_le r.property.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl r.property.2)
  have hei (r : HorizonTime H) : IntervalIntegrable e volume 0 r :=
    he.mono_set (by
      rw [uIcc_of_le r.property.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl r.property.2)
  have hE (t : HorizonTime H) (htT : t ≤ T) :
      R t ≤ 2 * (E₀ + JH) + (2 * L) * (∫ s in (0 : ℝ)..t, D s) := by
    have hfree (r : HorizonTime H) (hr : r ≤ t) :
        ‖forcingInput hH f hf s₀ w r - forcingInput hH g hg r₀ w r‖ ≤
          E₀ + JH + L * (∫ s in (0 : ℝ)..t, D s) := by
      have hint : ‖∫ s in (0 : ℝ)..r, f s - g s‖ ≤
          JH + L * (∫ s in (0 : ℝ)..t, D s) := by
        calc
          _ ≤ ∫ s in (0 : ℝ)..r, L * D s + e s := by
            apply (intervalIntegral.norm_integral_le_integral_norm r.property.1).trans
            apply intervalIntegral.integral_mono_ae_restrict r.property.1 (hfi r).norm
              (((hDc.const_mul L).intervalIntegrable _ _).add (hei r))
            filter_upwards [ae_restrict_of_ae hfg, ae_restrict_mem measurableSet_Icc]
              with s hfgs hs
            let s' : HorizonTime H := ⟨s, hs.1, hs.2.trans r.property.2⟩
            change ‖f s - g s‖ ≤ L * D s + e s
            rw [hDe s']
            exact (hfgs s'.property ((show s' ≤ r from hs.2).trans (hr.trans htT))).trans
              (add_le_add
                (mul_le_mul_of_nonneg_left (runningPathNorm_ge (x - y) s' s' le_rfl).2 hL)
                le_rfl)
          _ = L * (∫ s in (0 : ℝ)..r, D s) + (∫ s in (0 : ℝ)..r, e s) := by
            rw [intervalIntegral.integral_add ((hDc.const_mul L).intervalIntegrable _ _)
              (hei r), intervalIntegral.integral_const_mul]
          _ ≤ JH + L * (∫ s in (0 : ℝ)..t, D s) := by
            have hi : (∫ s in (0 : ℝ)..r, D s) ≤ ∫ s in (0 : ℝ)..t, D s := by
              apply intervalIntegral.integral_mono_interval le_rfl r.property.1 hr
                ?_ (hDc.intervalIntegrable _ _)
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact hDn s ⟨hs.1.le, hs.2.trans t.property.2⟩
            have heiH : (∫ s in (0 : ℝ)..r, e s) ≤ JH := by
              apply le_trans _ bill
              apply intervalIntegral.integral_mono_interval le_rfl r.property.1 r.property.2
                ?_ he
              filter_upwards [ae_restrict_mem measurableSet_Ioc,
                ae_restrict_of_ae enonneg] with s hs hes
              exact hes ⟨hs.1.le, hs.2⟩
            nlinarith [mul_le_mul_of_nonneg_left hi hL]
      have hi₁ := hf.mono_set (by
        rw [uIcc_of_le r.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl r.property.2)
      have hi₂ := hg.mono_set (by
        rw [uIcc_of_le r.property.1, uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl r.property.2)
      have heq : forcingInput hH f hf s₀ w r - forcingInput hH g hg r₀ w r =
          (s₀ - r₀) + (∫ s in (0 : ℝ)..r, f s - g s) := by
        change s₀ + (∫ s in (0 : ℝ)..r, f s) + w r -
          (r₀ + (∫ s in (0 : ℝ)..r, g s) + w r) = _
        rw [intervalIntegral.integral_sub hi₁ hi₂]
        abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)
    have hi : 0 ≤ ∫ s in (0 : ℝ)..t, D s :=
      intervalIntegral.integral_nonneg t.property.1 (fun s hs ↦ hDn s
        ⟨hs.1, hs.2.trans t.property.2⟩)
    have hb : R t ≤ 2 * (E₀ + JH + L * (∫ s in (0 : ℝ)..t, D s)) := by
      apply runningPathNorm_le (x - y) t (by positivity)
      intro s hs
      have hh := productReflection_error reflect (forcingInput hH f hf s₀ w)
        (forcingInput hH g hg r₀ w) s (by positivity :
          0 ≤ E₀ + JH + L * (∫ u in (0 : ℝ)..t, D u))
        (fun r hrs ↦ hfree r (hrs.trans hs))
      change ‖reflectedForcing hH reflect f hf s₀ w s -
        reflectedForcing hH reflect g hg r₀ w s‖ ≤ _ at hh
      simpa only [hx, hy, ContinuousMap.sub_apply] using hh
    linarith
  have hG := pathwise_integral_gronwall (H := (T : ℝ))
    (by positivity : 0 ≤ 2 * (E₀ + JH)) (by positivity : 0 ≤ 2 * L)
    D hDc (fun s hs ↦ hDn s ⟨hs.1, hs.2.trans T.property.2⟩) (by
      intro t ht
      let t' : HorizonTime H := ⟨t, ht.1, ht.2.trans T.property.2⟩
      change D (t' : ℝ) ≤ _
      rw [hDe t']
      exact hE t' ht.2)
  intro t htT
  have hb := hG t ⟨t.property.1, htT⟩
  rw [hDe] at hb
  apply ((runningPathNorm_ge (x - y) t t le_rfl).2.trans hb).trans
  gcongr
  exact t.property.2

end
end MindFormal.A617Choice
