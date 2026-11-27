import MindFormal.Run.RestartedActivity
import MindFormal.Tools.PairedReflection
set_option linter.style.header false

/-! The query's original additive noise, carried through a nonzero cut. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set MeasureTheory

theorem scalar_convolution {H ν : ℝ} (hH : 0 ≤ H) (hν : 0 < ν)
    (x w : C(HorizonTime H, ℝ)) (f : ℝ → ℝ)
    (hx : ScalarDynamics hH x w (fun s ↦ ν * (f s - x.IccExtend hH s)))
    (hf : ∀ s ∈ Icc 0 H, 0 ≤ f s) {b : ℝ} (hb : 0 ≤ b)
    (hw : ∀ t, |w t - w ⟨0, le_rfl, hH⟩| ≤ b) :
    ∀ t, |x t-expConv ν (x ⟨0,le_rfl,hH⟩) f t| ≤ 2*b := by
  have hfi : IntervalIntegrable f volume 0 H := by
    have hi := (hx.integrable.div_const ν).add ((x.IccExtend hH).continuous.intervalIntegrable 0 H)
    convert hi using 1
    funext s
    field_simp
    ring
  let m := expConv ν (x ⟨0,le_rfl,hH⟩) f
  have hm := expConv_integral (ν := ν) (x₀ := x ⟨0,le_rfl,hH⟩) hH hfi
  have hmc : ContinuousOn m (Icc 0 H) := by
    simpa only [uIcc_of_le hH] using hm.1.continuousOn
  let y : C(HorizonTime H, ℝ) := ⟨fun t ↦ m t, hmc.domRestrict⟩
  have hy0 : y ⟨0,le_rfl,hH⟩ = x ⟨0,le_rfl,hH⟩ := expConv_zero _ _ _
  have hy : ScalarDynamics hH y 0 (fun s ↦ ν*(f s-y.IccExtend hH s)) := by
    refine ⟨(hfi.sub ((y.IccExtend hH).continuous.intervalIntegrable 0 H)).const_mul ν, ?_, ?_⟩
    · refine ⟨0, rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ rfl, ?_⟩
      intro t
      have he := hm.2 0 t le_rfl t.property.1 t.property.2
      change m t = m 0+(∫ s in (0:ℝ)..(t:ℝ), ν*(f s-y.IccExtend hH s))+(0-0)+0
      rw [sub_self, add_zero, add_zero]
      convert (show m t = m 0+∫ s in (0:ℝ)..(t:ℝ), ν*(f s-m s) by linarith) using 2
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      exact congrArg (fun z ↦ ν*(f s-z))
        (Set.IccExtend_val hH y ⟨s,hs.1,hs.2.trans t.property.2⟩)
    · intro t
      change 0 ≤ Real.exp (-ν*t)*(x ⟨0,le_rfl,hH⟩+ν*∫ s in (0:ℝ)..(t:ℝ), Real.exp (ν*s)*f s)
      apply mul_nonneg (Real.exp_pos _).le
      exact add_nonneg (hx.nonnegative _) (mul_nonneg hν.le
        (intervalIntegral.integral_nonneg t.property.1 fun s hs ↦
          mul_nonneg (Real.exp_pos _).le (hf s ⟨hs.1,hs.2.trans t.property.2⟩)))
  intro t
  have hu := scalar_dissipative_upper_comparison hH x y w 0 _ _ hx hy.integrable
    hy.nonnegative (by
      obtain ⟨k,_,hm,_,he⟩ := hy.regulator
      exact ⟨k,hm,he⟩) t hb (by rw [hy0]; linarith)
    (by intro s _; simpa using hw s) (by
      intro s _ hs
      change ν*(f s-Set.IccExtend hH x s) ≤ ν*(f s-Set.IccExtend hH y s)
      simp only [Set.IccExtend_val]
      exact mul_le_mul_of_nonneg_left (by linarith) hν.le)
  have hl := scalar_dissipative_upper_comparison hH y x 0 w _ _ hy hx.integrable
    hx.nonnegative (by
      obtain ⟨k,_,hm,_,he⟩ := hx.regulator
      exact ⟨k,hm,he⟩) t hb (by rw [hy0]; linarith)
    (by intro s _; simpa only [ContinuousMap.zero_apply, sub_self, zero_sub, abs_neg] using hw s)
    (by
      intro s _ hs
      change ν*(f s-Set.IccExtend hH y s) ≤ ν*(f s-Set.IccExtend hH x s)
      simp only [Set.IccExtend_val]
      exact mul_le_mul_of_nonneg_left (by linarith) hν.le)
  change |x t-y t| ≤ 2*b
  exact abs_le.mpr ⟨by linarith, hu⟩

/-- The original query contraction bill follows from the actual convolution
inequality. The exponential rate is ν(1-L), retaining finite adjustment. -/
theorem convolution_contract {ν L d b X H : ℝ} (hν : 0 < ν) (hL0 : 0 ≤ L) (hd0 : 0 ≤ d)
    (hL : L < 1) (hb : 0 ≤ b) (hH : 0 ≤ H) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (he : ∀ t ∈ Icc 0 H, φ t ≤ expConv ν X (fun r ↦ d + L * φ r) t + 2 * b) :
    ∀ t ∈ Icc 0 H, φ t ≤ X*Real.exp (-ν*(1-L)*t)+(d+4*b)/(1-L) := by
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
  have hdiv : (d+2*L*b)/(1-L)+2*b ≤ (d+4*b)/(1-L) := by
    apply (le_div_iff₀ hden).mpr
    field_simp
    nlinarith
  linarith

end
end MindFormal.PageReductions.Query
