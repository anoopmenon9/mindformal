import MindFormal.Tools.PathwiseContinuation
import MindFormal.Tools.ReflectedExit

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- Joint reflected comparison. Every coordinate of the forcing is retained;
only the activity mask is reflected. The drivers need only be continuous. -/
theorem joint_reflected_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (s₀ r₀ : I → ℝ) (w z x y : C(HorizonTime H,I → ℝ))
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hfg : ∀ t : HorizonTime H, ‖f t-g t‖ ≤ L*‖x t-y t‖+R)
    (hx : reflectedForcing hH reflect f hf s₀ w=x)
    (hy : reflectedForcing hH reflect g hg r₀ z=y) :
    ∀ t, ‖x t-y t‖ ≤
      2*(‖s₀-r₀‖+H*R+‖w-z‖)*Real.exp (2*L*H) := by
  let E := runningPathNorm (x-y)
  let D : ℝ → ℝ := E.IccExtend hH
  have hDc : Continuous D := (E.IccExtend hH).continuous
  have hDe (t : HorizonTime H) : D t=E t := Set.IccExtend_val hH E t
  have hDn : ∀ s ∈ Icc 0 H, 0 ≤ D s := by
    intro s hs
    rw [hDe ⟨s,hs⟩]
    exact (runningPathNorm_ge (x-y) _ _ le_rfl).1
  have hfi (r : HorizonTime H) : IntervalIntegrable (fun t ↦ f t-g t) volume 0 r :=
    (hf.sub hg).mono_set (by
      rw [uIcc_of_le r.property.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl r.property.2)
  have hE (t : HorizonTime H) :
      E t ≤ 2*(‖s₀-r₀‖+H*R+‖w-z‖)+(2*L)*(∫ s in (0:ℝ)..t,D s) := by
    have hfree (r : HorizonTime H) (hr : r ≤ t) :
        ‖forcingInput hH f hf s₀ w r-forcingInput hH g hg r₀ z r‖ ≤
          ‖s₀-r₀‖+H*R+‖w-z‖+L*(∫ s in (0:ℝ)..t,D s) := by
      have hint : ‖∫ s in (0:ℝ)..r,f s-g s‖ ≤
          H*R+L*(∫ s in (0:ℝ)..t,D s) := by
        calc
          _ ≤ ∫ s in (0:ℝ)..r,L*D s+R := by
            apply (intervalIntegral.norm_integral_le_integral_norm r.property.1).trans
            apply intervalIntegral.integral_mono_on r.property.1 (hfi r).norm
              (((hDc.const_mul L).add continuous_const).intervalIntegrable _ _)
            intro s hs
            let s' : HorizonTime H := ⟨s,hs.1,hs.2.trans r.property.2⟩
            change ‖f s-g s‖ ≤ L*D s+R
            rw [hDe s']
            exact (hfg s').trans (add_le_add
              (mul_le_mul_of_nonneg_left (runningPathNorm_ge (x-y) s' s' le_rfl).2 hL)
              (le_rfl : R ≤ R))
          _ = L*(∫ s in (0:ℝ)..r,D s)+(r:ℝ)*R := by
            rw [intervalIntegral.integral_add
              ((hDc.const_mul L).intervalIntegrable _ _) intervalIntegrable_const,
              intervalIntegral.integral_const_mul]
            simp
          _ ≤ H*R+L*(∫ s in (0:ℝ)..t,D s) := by
            have hi : (∫ s in (0:ℝ)..r,D s) ≤ ∫ s in (0:ℝ)..t,D s := by
              apply intervalIntegral.integral_mono_interval le_rfl r.property.1 hr
                ?_ (hDc.intervalIntegrable _ _)
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact hDn s ⟨hs.1.le,hs.2.trans t.property.2⟩
            nlinarith [mul_le_mul_of_nonneg_right r.property.2 hR,
              mul_le_mul_of_nonneg_left hi hL]
      have hi₁ := hf.mono_set (by
        rw [uIcc_of_le r.property.1,uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl r.property.2)
      have hi₂ := hg.mono_set (by
        rw [uIcc_of_le r.property.1,uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl r.property.2)
      have he : forcingInput hH f hf s₀ w r-forcingInput hH g hg r₀ z r =
          (s₀-r₀)+(∫ s in (0:ℝ)..r,f s-g s)+(w-z) r := by
        change s₀+(∫ s in (0:ℝ)..r,f s)+w r-
          (r₀+(∫ s in (0:ℝ)..r,g s)+z r)=
          (s₀-r₀)+(∫ s in (0:ℝ)..r,f s-g s)+(w r-z r)
        rw [intervalIntegral.integral_sub hi₁ hi₂]
        abel
      rw [he]
      exact (norm_add_le _ _).trans
        ((add_le_add (norm_add_le _ _) le_rfl).trans (by
          have hw := (w-z).norm_coe_le_norm r
          linarith))
    have hi : 0 ≤ ∫ s in (0:ℝ)..t,D s :=
      intervalIntegral.integral_nonneg t.property.1 (fun s hs ↦ hDn s
        ⟨hs.1,hs.2.trans t.property.2⟩)
    have hb : E t ≤ 2*(‖s₀-r₀‖+H*R+‖w-z‖+L*(∫ s in (0:ℝ)..t,D s)) := by
      apply runningPathNorm_le (x-y) t (by positivity)
      intro s hs
      have hh := productReflection_error reflect (forcingInput hH f hf s₀ w)
        (forcingInput hH g hg r₀ z) s (by positivity :
          0 ≤ ‖s₀-r₀‖+H*R+‖w-z‖+L*(∫ u in (0:ℝ)..t,D u))
        (fun r hrs ↦ hfree r (hrs.trans hs))
      change ‖reflectedForcing hH reflect f hf s₀ w s-
        reflectedForcing hH reflect g hg r₀ z s‖ ≤ _ at hh
      simpa only [hx,hy,ContinuousMap.sub_apply] using hh
    linarith
  have hG := pathwise_integral_gronwall (H:=H)
    (by positivity : 0 ≤ 2*(‖s₀-r₀‖+H*R+‖w-z‖))
    (by positivity : 0 ≤ 2*L) D hDc hDn (by
      intro t ht
      simpa only [hDe ⟨t,ht⟩] using hE ⟨t,ht⟩)
  intro t
  have hb := hG t t.property
  rw [hDe] at hb
  apply ((runningPathNorm_ge (x-y) t t le_rfl).2.trans hb).trans
  gcongr
  exact t.property.2

/-- The same joint estimate through a first-contact time; only the
coefficient comparison before that contact is used. -/
theorem joint_reflected_stopped_bound {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (s₀ r₀ : I → ℝ) (w z x y : C(HorizonTime H,I → ℝ))
    (T : HorizonTime H)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hfg : ∀ t : HorizonTime H, t ≤ T → ‖f t-g t‖ ≤ L*‖x t-y t‖+R)
    (hx : reflectedForcing hH reflect f hf s₀ w=x)
    (hy : reflectedForcing hH reflect g hg r₀ z=y) :
    ∀ t, t ≤ T → ‖x t-y t‖ ≤
      2*(‖s₀-r₀‖+H*R+‖w-z‖)*Real.exp (2*L*H) := by
  let E := runningPathNorm (x-y)
  let D : ℝ → ℝ := E.IccExtend hH
  have hDc : Continuous D := (E.IccExtend hH).continuous
  have hDe (t : HorizonTime H) : D t=E t := Set.IccExtend_val hH E t
  have hDn : ∀ s ∈ Icc 0 H, 0 ≤ D s := by
    intro s hs
    rw [hDe ⟨s,hs⟩]
    exact (runningPathNorm_ge (x-y) _ _ le_rfl).1
  have hfi (r : HorizonTime H) : IntervalIntegrable (fun t ↦ f t-g t) volume 0 r :=
    (hf.sub hg).mono_set (by
      rw [uIcc_of_le r.property.1,uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl r.property.2)
  have hE (t : HorizonTime H) (htT : t ≤ T) :
      E t ≤ 2*(‖s₀-r₀‖+H*R+‖w-z‖)+(2*L)*(∫ s in (0:ℝ)..t,D s) := by
    have hfree (r : HorizonTime H) (hr : r ≤ t) :
        ‖forcingInput hH f hf s₀ w r-forcingInput hH g hg r₀ z r‖ ≤
          ‖s₀-r₀‖+H*R+‖w-z‖+L*(∫ s in (0:ℝ)..t,D s) := by
      have hint : ‖∫ s in (0:ℝ)..r,f s-g s‖ ≤
          H*R+L*(∫ s in (0:ℝ)..t,D s) := by
        calc
          _ ≤ ∫ s in (0:ℝ)..r,L*D s+R := by
            apply (intervalIntegral.norm_integral_le_integral_norm r.property.1).trans
            apply intervalIntegral.integral_mono_on r.property.1 (hfi r).norm
              (((hDc.const_mul L).add continuous_const).intervalIntegrable _ _)
            intro s hs
            let s' : HorizonTime H := ⟨s,hs.1,hs.2.trans r.property.2⟩
            change ‖f s-g s‖ ≤ L*D s+R
            rw [hDe s']
            exact (hfg s' ((show s' ≤ r from hs.2).trans (hr.trans htT))).trans (add_le_add
              (mul_le_mul_of_nonneg_left (runningPathNorm_ge (x-y) s' s' le_rfl).2 hL)
              (le_rfl : R ≤ R))
          _ = L*(∫ s in (0:ℝ)..r,D s)+(r:ℝ)*R := by
            rw [intervalIntegral.integral_add
              ((hDc.const_mul L).intervalIntegrable _ _) intervalIntegrable_const,
              intervalIntegral.integral_const_mul]
            simp
          _ ≤ H*R+L*(∫ s in (0:ℝ)..t,D s) := by
            have hi : (∫ s in (0:ℝ)..r,D s) ≤ ∫ s in (0:ℝ)..t,D s := by
              apply intervalIntegral.integral_mono_interval le_rfl r.property.1 hr
                ?_ (hDc.intervalIntegrable _ _)
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact hDn s ⟨hs.1.le,hs.2.trans t.property.2⟩
            nlinarith [mul_le_mul_of_nonneg_right r.property.2 hR,
              mul_le_mul_of_nonneg_left hi hL]
      have hi₁ := hf.mono_set (by
        rw [uIcc_of_le r.property.1,uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl r.property.2)
      have hi₂ := hg.mono_set (by
        rw [uIcc_of_le r.property.1,uIcc_of_le hH]
        exact Icc_subset_Icc le_rfl r.property.2)
      have he : forcingInput hH f hf s₀ w r-forcingInput hH g hg r₀ z r =
          (s₀-r₀)+(∫ s in (0:ℝ)..r,f s-g s)+(w-z) r := by
        change s₀+(∫ s in (0:ℝ)..r,f s)+w r-
          (r₀+(∫ s in (0:ℝ)..r,g s)+z r)=
          (s₀-r₀)+(∫ s in (0:ℝ)..r,f s-g s)+(w r-z r)
        rw [intervalIntegral.integral_sub hi₁ hi₂]
        abel
      rw [he]
      exact (norm_add_le _ _).trans
        ((add_le_add (norm_add_le _ _) le_rfl).trans (by
          have hw := (w-z).norm_coe_le_norm r
          linarith))
    have hi : 0 ≤ ∫ s in (0:ℝ)..t,D s :=
      intervalIntegral.integral_nonneg t.property.1 (fun s hs ↦ hDn s
        ⟨hs.1,hs.2.trans t.property.2⟩)
    have hb : E t ≤ 2*(‖s₀-r₀‖+H*R+‖w-z‖+L*(∫ s in (0:ℝ)..t,D s)) := by
      apply runningPathNorm_le (x-y) t (by positivity)
      intro s hs
      have hh := productReflection_error reflect (forcingInput hH f hf s₀ w)
        (forcingInput hH g hg r₀ z) s (by positivity :
          0 ≤ ‖s₀-r₀‖+H*R+‖w-z‖+L*(∫ u in (0:ℝ)..t,D u))
        (fun r hrs ↦ hfree r (hrs.trans hs))
      change ‖reflectedForcing hH reflect f hf s₀ w s-
        reflectedForcing hH reflect g hg r₀ z s‖ ≤ _ at hh
      simpa only [hx,hy,ContinuousMap.sub_apply] using hh
    linarith
  have hG := pathwise_integral_gronwall (H:=(T:ℝ))
    (by positivity : 0 ≤ 2*(‖s₀-r₀‖+H*R+‖w-z‖))
    (by positivity : 0 ≤ 2*L) D hDc (fun s hs ↦ hDn s ⟨hs.1,hs.2.trans T.property.2⟩) (by
      intro t ht
      let t' : HorizonTime H := ⟨t,ht.1,ht.2.trans T.property.2⟩
      change D (t':ℝ) ≤ _
      rw [hDe t']
      exact hE t' ht.2)
  intro t htT
  have hb := hG t ⟨t.property.1,htT⟩
  rw [hDe] at hb
  apply ((runningPathNorm_ge (x-y) t t le_rfl).2.trans hb).trans
  gcongr
  exact t.property.2

/-- Closing the stopped estimate uses continuity of the complete joint
error. The local estimate is needed only through a first contact; it is not
a premise that the original path already stays in the desired corridor. -/
theorem close_first_exit {H δ : ℝ} {I : Type*} [Fintype I]
    (hH : 0≤H) (x y : C(HorizonTime H,I → ℝ))
    (hstart : ‖x ⟨0,le_rfl,hH⟩-y ⟨0,le_rfl,hH⟩‖<δ)
    (hstop : ∀ T : HorizonTime H,
      (∀ t, t≤T → ‖x t-y t‖≤δ) → ‖x T-y T‖<δ) :
    ∀ t,‖x t-y t‖<δ := by
  intro t
  by_contra hn
  obtain ⟨T,_,hT,hpre⟩ := continuousPath_first_exit hH (x-y)
    hstart ⟨t,le_of_not_gt hn⟩
  have hh := hstop T hpre
  change ‖x T-y T‖=δ at hT
  exact (ne_of_lt hh) hT

/-- A local coefficient estimate on the fixed stopped set closes a strict
joint tube. No assumption that the successful corridor already holds is used. -/
theorem closed_joint_tube {H δ : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (s₀ r₀ : I → ℝ) (w z x y : C(HorizonTime H,I → ℝ))
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hfg : ∀ t : HorizonTime H,‖x t-y t‖ ≤ δ →
      ‖f t-g t‖ ≤ L*‖x t-y t‖+R)
    (hx : reflectedForcing hH reflect f hf s₀ w=x)
    (hy : reflectedForcing hH reflect g hg r₀ z=y)
    (hstart : ‖x ⟨0,le_rfl,hH⟩-y ⟨0,le_rfl,hH⟩‖ < δ)
    (hbudget : 2*(‖s₀-r₀‖+H*R+‖w-z‖)*Real.exp (2*L*H) < δ) :
    ∀ t,‖x t-y t‖ < δ := by
  apply close_first_exit hH x y hstart
  intro T hpre
  exact (joint_reflected_stopped_bound hH reflect f g hf hg s₀ r₀ w z x y T
    hL hR (fun t ht ↦ hfg t (hpre t ht)) hx hy T le_rfl).trans_lt hbudget

end
end MindFormal.ReceiptTiming
