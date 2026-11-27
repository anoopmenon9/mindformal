import MindFormal.Chapters.Ch02.ListLearningRun
import MindFormal.Run.WritingVariation
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators Topology

/-- The complete coefficient, including the derivative of presence, has
exactly the accumulated feedback in (16.2). -/
theorem companion_feedback_integral {η τ Q a b : ℝ} {h h' : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : Continuous h') :
    (∫ t in a..b, -η*Q*h t*(h' t-h t/τ)) = η*Q*shockFeedback τ h b a := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt
  have hi : (∫ t in a..b, h t*h' t) = (h b^2-h a^2)/2 := by
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ h s^2/2) (h t*h' t) t := by
      intro t _
      convert ((hh t).pow 2).div_const 2 using 1 ; ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hc.mul hh').intervalIntegrable a b)
    linarith
  have he : (fun t ↦ -η*Q*h t*(h' t-h t/τ)) =
      fun t ↦ (-η*Q)*(h t*h' t)+(η*Q/τ)*(h t^2) := by funext t; ring
  have hi1 : IntervalIntegrable (fun t ↦ (-η*Q)*(h t*h' t)) volume a b :=
    ((hc.mul hh').const_mul _).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun t ↦ (η*Q/τ)*(h t^2)) volume a b :=
    ((hc.pow 2).const_mul _).intervalIntegrable a b
  rw [he, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi]
  unfold shockFeedback
  ring

/-- A solution of the stated scalar comparison equation is identified with
the quadrature, even when the shock delivery is only integrable. -/
theorem companion_linear_identification {η τ Q H : ℝ} {h h' R z : ℝ → ℝ}
    (hH : 0 ≤ H) (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : Continuous h')
    (hR : IntervalIntegrable R volume 0 H) (hz : Continuous z)
    (heq : ∀ t ∈ Icc 0 H, z t = ∫ s in (0 : ℝ)..t,
      η*h s*(R s+Q*(h' s-h s/τ)*z s)) :
    z H = learnedFactor η τ h R H Q := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt
  let mu : ℝ → ℝ := fun t ↦ -η*Q*h t*(h' t-h t/τ)
  let F : ℝ → ℝ := fun t ↦ η*h t*R t
  have hmu : Continuous mu := by dsimp [mu]; fun_prop
  have hF : IntervalIntegrable F volume 0 H :=
    hR.continuousOn_mul ((hc.const_mul η).continuousOn)
  have hv := linear_variation (W0 := 0) hH z 0 mu F
    (hmu.intervalIntegrable 0 H) hF hz continuous_const (by
      intro t ht
      simpa only [zero_add, Pi.zero_apply, add_zero] using
        (heq t ht).trans (intervalIntegral.integral_congr (fun s _ ↦ by dsimp [F, mu]; ring)))
  simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, sub_self,
    add_zero, zero_add] at hv
  rw [hv, learnedFactor, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hH] at hs
  have hsI : IntervalIntegrable mu volume 0 s := hmu.intervalIntegrable 0 s
  have hsub := intervalIntegral.integral_interval_sub_left
    (hmu.intervalIntegrable 0 H) hsI
  have hf : (∫ u in (0 : ℝ)..s, mu u)-(∫ u in (0 : ℝ)..H, mu u) =
      -η*Q*shockFeedback τ h H s := by
    have he := companion_feedback_integral (η := η) (τ := τ) (Q := Q)
      (a := s) (b := H) hh hh'
    change (∫ u in s..H, mu u) = _ at he
    linarith
  dsimp only [F]
  rw [show Real.exp (-(∫ u in (0 : ℝ)..H, mu u)) *
      (Real.exp (∫ u in (0 : ℝ)..s, mu u)*(η*h s*R s)) =
      η*(R s*(h s*Real.exp ((∫ u in (0 : ℝ)..s, mu u)-
        (∫ u in (0 : ℝ)..H, mu u)))) by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]; ring]
  rw [hf]

/-- The rank-one linear drift is Lipschitz in the maximum norm with its
row-sum bound, retaining every reference-eligible cue. -/
theorem companion_linear_lipschitz {D : Type*} [Fintype D]
    (γ v w : D → ℝ) {η h h' τ R L : ℝ}
    (hL : ∀ i, ∑ j, |η*h*(h'-h/τ)*γ i*γ j| ≤ L) (i : D) :
    |η*h*γ i*(R+(h'-h/τ)*∑ j, γ j*v j)-
      η*h*γ i*(R+(h'-h/τ)*∑ j, γ j*w j)| ≤ L*‖v-w‖ := by
  have he : η*h*γ i*(R+(h'-h/τ)*∑ j, γ j*v j)-
      η*h*γ i*(R+(h'-h/τ)*∑ j, γ j*w j) =
      ∑ j, (η*h*(h'-h/τ)*γ i*γ j)*(v j-w j) := by
    calc
      _ = (η*h*(h'-h/τ)*γ i)*(∑ j, γ j*(v j-w j)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  rw [he]
  calc
    _ ≤ ∑ j, |(η*h*(h'-h/τ)*γ i*γ j)*(v j-w j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |η*h*(h'-h/τ)*γ i*γ j| * ‖v-w‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v-w) j)
        (abs_nonneg _)
    _ = (∑ j, |η*h*(h'-h/τ)*γ i*γ j|) * ‖v-w‖ := by rw [Finset.sum_mul]
    _ ≤ L*‖v-w‖ := mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)

/-- Integrated finite-dimensional Grönwall with a continuous innovation.
The reference equation is the mathematical comparison being asked about;
the defect is between the complete drift and that comparison at the same
value. No estimate of a solved noisy path is assumed. -/
theorem finite_drift_comparison {D : Type*} [Fintype D]
    {H e0 b d L : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (v w M F K : ℝ → D → ℝ) (hv : Continuous v) (hw : Continuous w)
    (hF : ∀ i, IntervalIntegrable (fun t ↦ F t i) volume 0 H)
    (hK : ∀ i, IntervalIntegrable (fun t ↦ K t i) volume 0 H)
    (hvEq : ∀ t ∈ Icc 0 H, ∀ i,
      v t i = v 0 i+(∫ s in (0 : ℝ)..t, F s i)+M t i)
    (hwEq : ∀ t ∈ Icc 0 H, ∀ i,
      w t i = w 0 i+∫ s in (0 : ℝ)..t, K s i)
    (h0 : ‖v 0-w 0‖ ≤ e0)
    (hM : ∀ t ∈ Icc 0 H, ‖M t‖ ≤ b)
    (hdef : ∀ t ∈ Icc 0 H, ∀ i, |F t i-K t i| ≤ d+L*‖v t-w t‖) :
    ∀ t ∈ Icc 0 H, ‖v t-w t‖ ≤ (e0+b+H*d)*Real.exp (L*H) := by
  have he0 : 0 ≤ e0 := (norm_nonneg _).trans h0
  have hb : 0 ≤ b := (norm_nonneg _).trans (hM 0 ⟨le_rfl,hH⟩)
  let φ : ℝ → ℝ := fun t ↦ ‖v t-w t‖
  have hφ : Continuous φ := (hv.sub hw).norm
  have hpre : ∀ t ∈ Icc 0 H, φ t ≤ e0+b+H*d+L*∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    have hs : uIcc 0 t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1,uIcc_of_le hH]; exact Icc_subset_Icc le_rfl ht.2
    have hbound : 0 ≤ e0+b+H*d+L*∫ s in (0 : ℝ)..t, φ s := by
      have hi : 0 ≤ ∫ s in (0 : ℝ)..t, φ s :=
        intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
      positivity
    apply (pi_norm_le_iff_of_nonneg hbound).mpr
    intro i
    have hf := (hF i).mono_set hs
    have hk := (hK i).mono_set hs
    have hi : |∫ s in (0 : ℝ)..t, F s i-K s i| ≤ d*t+L*∫ s in (0 : ℝ)..t, φ s := by
      calc
        _ ≤ ∫ s in (0 : ℝ)..t, |F s i-K s i| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, d+L*φ s := by
          apply intervalIntegral.integral_mono_on ht.1 (hf.sub hk).abs
            ((continuous_const.add (hφ.const_mul L)).intervalIntegrable 0 t)
          intro s hs'
          exact hdef s ⟨hs'.1,hs'.2.trans ht.2⟩ i
        _ = _ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hφ.const_mul L).intervalIntegrable 0 t),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
          simp only [sub_zero, smul_eq_mul]
          ring
    have he : v t i-w t i = (v 0 i-w 0 i)+
        (∫ s in (0 : ℝ)..t, F s i-K s i)+M t i := by
      rw [intervalIntegral.integral_sub hf hk,hvEq t ht i,hwEq t ht i]
      ring
    rw [Pi.sub_apply,Real.norm_eq_abs,he]
    have hstart : |v 0 i-w 0 i| ≤ e0 := by
      exact (show |v 0 i-w 0 i| ≤ ‖v 0-w 0‖ by
        simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (v 0-w 0) i).trans h0
    have hnoise : |M t i| ≤ b := by
      exact (show |M t i| ≤ ‖M t‖ by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (M t) i).trans (hM t ht)
    have htri := (abs_add_le ((v 0 i-w 0 i)+(∫ s in (0 : ℝ)..t, F s i-K s i))
      (M t i)).trans (add_le_add (abs_add_le _ _) le_rfl)
    have htd : d*t ≤ H*d := by nlinarith [ht.2]
    linarith
  have hg := le_mul_exp_of_le_add_integral hL hφ (fun _ ↦ norm_nonneg _) hpre
  intro t ht
  exact (hg t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)) (by positivity))

/-- The vector p z solves the reference linear equation (16.1), with all
eligible contexts in Q. This is an identity of the mathematical comparison. -/
theorem companion_vector_equation {D : Type*} [Fintype D]
    (γ : D → ℝ) {η τ H : ℝ} {h h' R z : ℝ → ℝ}
    (heq : ∀ t ∈ Icc 0 H, z t = ∫ s in (0 : ℝ)..t,
      η*h s*(R s+(∑ j, γ j^2)*(h' s-h s/τ)*z s)) :
    ∀ t ∈ Icc 0 H, ∀ i, γ i*z t =
      ∫ s in (0 : ℝ)..t, η*h s*γ i*
        (R s+(h' s-h s/τ)*∑ j, γ j*(γ j*z s)) := by
  intro t ht i
  rw [heq t ht, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  have hs : (∑ j, γ j*(γ j*z s)) = (∑ j, γ j^2)*z s := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  dsimp only
  rw [hs]
  ring

/-- (16.4) on the actual complete run, with a reference solution of the
stated linear equation. The full III defect is priced at the same value,
and every component of the actual value innovation is charged. -/
theorem companion_value_run {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (b : Fin n) (a : T) (γ : Fin N → ℝ)
    {H e0 bv dv Lv : ℝ} {h h' R z : ℝ → ℝ}
    (hH : 0 ≤ H) (he0 : 0 ≤ e0) (hb : 0 ≤ bv) (hdv : 0 ≤ dv) (hLv : 0 ≤ Lv)
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : Continuous h')
    (hR : IntervalIntegrable R volume 0 H) (hz : Continuous z)
    (hzEq : ∀ t ∈ Icc 0 H, z t = ∫ s in (0 : ℝ)..t,
      G.data.η b*h s*(R s+(∑ j, γ j^2)*(h' s-h s/G.data.τ a)*z s))
    (hstart : ∀ i, |mindValue (G.state 0) i b a| ≤ e0)
    (hnoise : ∀ t ∈ Icc 0 H, ∀ i,
      |G.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))| ≤ bv)
    (hrow : ∀ t ∈ Icc 0 H, ∀ i,
      ∑ j, |G.data.η b*h t*(h' t-h t/G.data.τ a)*γ i*γ j| ≤ Lv)
    (hdefect : ∀ t ∈ Icc 0 H, ∀ i,
      |assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
          (.inr (.inr (.inl (i,b,a))))-
        G.data.η b*h t*γ i*(R t+(h' t-h t/G.data.τ a)*
          ∑ j, γ j*mindValue (G.state t) j b a)| ≤ dv) :
    z H = learnedFactor (G.data.η b) (G.data.τ a) h R H (∑ j, γ j^2) ∧
    ∀ t ∈ Icc 0 H, ∀ i,
      |mindValue (G.state t) i b a-γ i*z t| ≤
        (e0+bv+H*dv)*Real.exp (Lv*H) := by
  refine ⟨companion_linear_identification hH hh hh' hR hz hzEq, ?_⟩
  let v : ℝ → Fin N → ℝ := fun t i ↦ mindValue (G.state t) i b a
  let w : ℝ → Fin N → ℝ := fun t i ↦ γ i*z t
  let F : ℝ → Fin N → ℝ := fun t i ↦
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t)
      (.inr (.inr (.inl (i,b,a))))
  let K : ℝ → Fin N → ℝ := fun t i ↦ G.data.η b*h t*γ i*
    (R t+(h' t-h t/G.data.τ a)*∑ j, γ j*w t j)
  let M : ℝ → Fin N → ℝ := fun t i ↦
    G.driver t.toNNReal (.inr (.inr (.inl (i,b,a))))
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh t).continuousAt
  have hv : Continuous v := continuous_pi fun i ↦ by dsimp [v,mindValue]; fun_prop
  have hw : Continuous w := continuous_pi fun i ↦ continuous_const.mul hz
  have hK (i) : IntervalIntegrable (fun t ↦ K t i) volume 0 H := by
    have ht : Continuous (fun t ↦ (h' t-h t/G.data.τ a)*∑ j, γ j*w t j) := by
      dsimp [w]; fun_prop
    exact (hR.add (ht.intervalIntegrable 0 H)).continuousOn_mul
      (((hc.const_mul (G.data.η b)).mul continuous_const).continuousOn)
  have hz0 : z 0 = 0 := by simpa using hzEq 0 ⟨le_rfl,hH⟩
  have hinit : ‖v 0-w 0‖ ≤ e0 := by
    apply (pi_norm_le_iff_of_nonneg he0).mpr
    intro i
    simpa [v,w,hz0,Real.norm_eq_abs] using hstart i
  have hMi : ∀ t ∈ Icc 0 H, ‖M t‖ ≤ bv := by
    intro t ht
    apply (pi_norm_le_iff_of_nonneg hb).mpr
    intro i
    simpa only [M,Real.norm_eq_abs] using hnoise t ht i
  have hg := finite_drift_comparison hH hdv hLv v w M F K hv hw
    (fun i ↦ physicalGlobal_drift_coordinate_integrable G _ le_rfl hH) hK
    (fun t ht i ↦ by
      have he := physicalGlobal_increment G (.inr (.inr (.inl (i,b,a)))) rfl le_rfl ht.1
      simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero] at he
      dsimp [v,F,M,mindValue]
      linarith)
    (fun t ht i ↦ by
      have he := companion_vector_equation γ hzEq t ht i
      simpa [w,K,hz0] using he)
    hinit hMi (by
      intro t ht i
      have hl := companion_linear_lipschitz γ (v t) (w t) (R := R t) (hrow t ht) i
      have hd := hdefect t ht i
      have he : F t i-K t i =
          (F t i-G.data.η b*h t*γ i*(R t+(h' t-h t/G.data.τ a)*∑ j, γ j*v t j))+
          (G.data.η b*h t*γ i*(R t+(h' t-h t/G.data.τ a)*∑ j, γ j*v t j)-K t i) := by ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add hd hl))
  intro t ht i
  exact (show |v t i-w t i| ≤ ‖v t-w t‖ by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (v t-w t) i).trans (hg t ht)

end
end MindFormal
