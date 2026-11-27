import MindFormal.Tools.ReflectedExit
import Mathlib.Topology.ContinuousMap.Ordered
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

/-- 02.20 RP9 and paragraph 4, constant additive amplitudes: integrable
forcing differences bounded by L times a continuous nonnegative discrepancy
plus an integrable mismatch give the corresponding free-input bound. H>=0,
finite coordinates, nonnegative L, start/driver bounds and a uniform bound
Delta on prefix mismatch integrals are the complete hypotheses. The driver
bound is needed only through the tested prefix. No state
corridor or event probability is assumed. -/
theorem forcingInput_corridor {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (a b : I → ℝ) (w v : C(HorizonTime H, I → ℝ))
    {d0 dw L Δ : ℝ} (hL : 0 ≤ L) (hstart : ‖a - b‖ ≤ d0)
    (t : HorizonTime H) (hdriver : ∀ s, s ≤ t → ‖w s - v s‖ ≤ dw)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hbudget : ∀ s : HorizonTime H, (∫ u in (0 : ℝ)..(s : ℝ), m u) ≤ Δ)
    (D : ℝ → ℝ) (hD : Continuous D)
    (hDn : ∀ s ∈ Icc 0 H, 0 ≤ D s)
    (hfg : ∀ s : HorizonTime H, s ≤ t → ‖f s - g s‖ ≤ L*D s+m s) :
    ∀ r, r ≤ t →
      ‖forcingInput hH f hf a w r-forcingInput hH g hg b v r‖ ≤
        d0+dw+Δ+L*(∫ u in (0 : ℝ)..(t : ℝ), D u) := by
  intro r hr
  have hsub : uIcc (0 : ℝ) r ⊆ uIcc 0 H := by
    rw [uIcc_of_le r.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl r.property.2
  have hfr := hf.mono_set hsub
  have hgr := hg.mono_set hsub
  have hmr := hm.mono_set hsub
  have hid : IntervalIntegrable D volume 0 (r : ℝ) := hD.intervalIntegrable _ _
  have hint : ‖(∫ s in (0 : ℝ)..(r : ℝ), f s) -
      (∫ s in (0 : ℝ)..(r : ℝ), g s)‖ ≤
      L*(∫ s in (0 : ℝ)..(t : ℝ), D s)+Δ := by
    rw [← intervalIntegral.integral_sub hfr hgr]
    calc
      _ ≤ ∫ s in (0 : ℝ)..(r : ℝ), L*D s+m s := by
        apply (intervalIntegral.norm_integral_le_integral_norm r.property.1).trans
        apply intervalIntegral.integral_mono_on r.property.1 (hfr.sub hgr).norm
          ((hid.const_mul L).add hmr)
        intro s hs
        exact hfg ⟨s, hs.1, hs.2.trans r.property.2⟩ (hs.2.trans hr)
      _ = L*(∫ s in (0 : ℝ)..(r : ℝ), D s) +
          (∫ s in (0 : ℝ)..(r : ℝ), m s) := by
        rw [intervalIntegral.integral_add (hid.const_mul L) hmr,
          intervalIntegral.integral_const_mul]
      _ ≤ L*(∫ s in (0 : ℝ)..(t : ℝ), D s)+Δ := by
        apply add_le_add _ (hbudget r)
        apply mul_le_mul_of_nonneg_left _ hL
        apply intervalIntegral.integral_mono_interval le_rfl r.property.1 hr
          _ (hD.intervalIntegrable _ _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hDn s ⟨hs.1.le, hs.2.trans t.property.2⟩
  change ‖(a+(∫ s in (0 : ℝ)..(r : ℝ), f s)+w r) -
    (b+(∫ s in (0 : ℝ)..(r : ℝ), g s)+v r)‖ ≤ _
  rw [show (a+(∫ s in (0 : ℝ)..(r : ℝ), f s)+w r) -
      (b+(∫ s in (0 : ℝ)..(r : ℝ), g s)+v r) =
      (a - b)+((∫ s in (0 : ℝ)..(r : ℝ), f s)-
        (∫ s in (0 : ℝ)..(r : ℝ), g s))+(w r - v r) by abel]
  let u := (∫ s in (0 : ℝ)..(r : ℝ), f s)-(∫ s in (0 : ℝ)..(r : ℝ), g s)
  change ‖(a - b)+u+(w r - v r)‖ ≤ _
  change ‖u‖ ≤ _ at hint
  have h1 := norm_add_le ((a - b)+u) (w r - v r)
  have h2 := norm_add_le (a - b) u
  linarith [hdriver r hr]

/-- 02.20 RP9/paragraph 4, constant additive forcing: for two reflected
integral paths on H>=0 with integrable forcing, continuous drivers and the
same floor mask, a forcing difference <=L*state error+m through T gives
distance <=2*(d0+dw+Delta)*exp(2*L*t) through T. Starts/drivers have their
stated bounds; d0,dw,Delta,L are nonnegative and every prefix integral of m
is <=Delta. This handles merely integrable time forcing and all endpoints. -/
theorem reflectedForcing_corridor_prefix {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (a b : I → ℝ) (w v x y : C(HorizonTime H, I → ℝ))
    (hx : reflectedForcing hH reflect f hf a w = x)
    (hy : reflectedForcing hH reflect g hg b v = y)
    {d0 dw L Δ : ℝ} (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖a - b‖ ≤ d0)
    (T : HorizonTime H) (hdriver : ∀ s, s ≤ T → ‖w s - v s‖ ≤ dw)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hbudget : ∀ s : HorizonTime H, (∫ u in (0 : ℝ)..(s : ℝ), m u) ≤ Δ)
    (hfg : ∀ s : HorizonTime H, s ≤ T → ‖f s - g s‖ ≤ L*‖x s - y s‖+m s) :
    ∀ t, t ≤ T → ‖x t - y t‖ ≤ 2*(d0+dw+Δ)*Real.exp (2*L*(t : ℝ)) := by
  let E := runningPathNorm (x - y)
  let D : ℝ → ℝ := E.IccExtend hH
  have hD : Continuous D := (E.IccExtend hH).continuous
  have he (t : HorizonTime H) : D t = E t := Set.IccExtend_val hH E t
  have hn : ∀ s ∈ Icc 0 H, 0 ≤ D s := by
    intro s hs
    rw [he ⟨s, hs⟩]
    exact (runningPathNorm_ge (x - y) _ _ le_rfl).1
  have hb (t : HorizonTime H) (ht : t ≤ T) :
      E t ≤ 2*(d0+dw+Δ)+(2*L)*(∫ s in (0 : ℝ)..(t : ℝ), D s) := by
    have hi : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), D s :=
      intervalIntegral.integral_nonneg t.property.1
        (fun s hs ↦ hn s ⟨hs.1, hs.2.trans t.property.2⟩)
    have hfree := forcingInput_corridor hH f g hf hg a b w v hL hstart t
      (fun s hs ↦ hdriver s (hs.trans ht)) m hm hbudget D hD hn (by
        intro s hs
        have hsD : ‖x s - y s‖ ≤ D s := by
          rw [he]
          exact (runningPathNorm_ge (x - y) s s le_rfl).2
        exact (hfg s (hs.trans ht)).trans
          (add_le_add (mul_le_mul_of_nonneg_left hsD hL) (le_refl _)))
    have hbound : E t ≤ 2*(d0+dw+Δ+L*(∫ s in (0 : ℝ)..(t : ℝ), D s)) := by
      apply runningPathNorm_le (x - y) t (by positivity)
      intro s hs
      have hh := productReflection_error reflect (forcingInput hH f hf a w)
        (forcingInput hH g hg b v) s (by positivity :
          0 ≤ d0+dw+Δ+L*(∫ s in (0 : ℝ)..(t : ℝ), D s))
        (fun r hrs ↦ hfree r (hrs.trans hs))
      change ‖reflectedForcing hH reflect f hf a w s-
        reflectedForcing hH reflect g hg b v s‖ ≤ _ at hh
      rw [hx, hy] at hh
      exact hh
    linarith
  have hgr := pathwise_integral_gronwall (H := (T : ℝ))
    (by positivity : 0 ≤ 2*(d0+dw+Δ)) (by positivity : 0 ≤ 2*L)
    D hD (fun s hs ↦ hn s ⟨hs.1, hs.2.trans T.property.2⟩) (by
      intro s hs
      simpa only [he ⟨s, hs.1, hs.2.trans T.property.2⟩] using
        hb ⟨s, hs.1, hs.2.trans T.property.2⟩ hs.2)
  intro t ht
  have hh := hgr t ⟨t.property.1, ht⟩
  rw [he] at hh
  exact (runningPathNorm_ge (x - y) t t le_rfl).2.trans hh

/-- 02.20 RP7 and paragraph 4, constant-amplitude box closure: the preceding
integrable-forcing hypotheses need hold only while the two paths are within
radius R. If their initial distance is below R and the computed Gronwall
error is strictly below R, first contact is impossible, including contact at
H. Thus the error bound and strict enclosure hold on the entire closed horizon.
No enclosure or corridor is assumed; the drift bound is a local coefficient
condition along compared paths. The initial distance condition may be derived
from equal physical starts and zero drivers in applications. -/
theorem reflectedForcing_corridor_closed {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (a b : I → ℝ) (w v x y : C(HorizonTime H, I → ℝ))
    (hx : reflectedForcing hH reflect f hf a w = x)
    (hy : reflectedForcing hH reflect g hg b v = y)
    {d0 dw L Δ R : ℝ} (hd0 : 0 ≤ d0) (hdw : 0 ≤ dw) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (hstart : ‖a - b‖ ≤ d0)
    (hdriver : ∀ T, (∀ s, s ≤ T → ‖x s - y s‖ ≤ R) →
      ∀ s, s ≤ T → ‖w s - v s‖ ≤ dw)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hbudget : ∀ s : HorizonTime H, (∫ u in (0 : ℝ)..(s : ℝ), m u) ≤ Δ)
    (hlocal : ∀ s : HorizonTime H, ‖x s - y s‖ ≤ R →
      ‖f s - g s‖ ≤ L*‖x s - y s‖+m s)
    (hzero : ‖x ⟨0, le_rfl, hH⟩-y ⟨0, le_rfl, hH⟩‖ < R)
    (hclose : 2*(d0+dw+Δ)*Real.exp (2*L*H) < R) :
    ∀ t, ‖x t - y t‖ ≤ 2*(d0+dw+Δ)*Real.exp (2*L*H) ∧ ‖x t - y t‖ < R := by
  have htime (t : HorizonTime H) :
      2*(d0+dw+Δ)*Real.exp (2*L*(t : ℝ)) ≤ 2*(d0+dw+Δ)*Real.exp (2*L*H) := by
    gcongr
    exact t.property.2
  have hinside : ∀ t, ‖x t - y t‖ < R := by
    by_contra hh
    obtain ⟨t, ht⟩ := not_forall.mp hh
    obtain ⟨T, _, hT, hpre⟩ := continuousPath_first_exit hH (x - y) hzero
      ⟨t, le_of_not_gt ht⟩
    have hb := reflectedForcing_corridor_prefix hH reflect f g hf hg a b w v x y
      hx hy hd0 hdw hL hΔ hstart T (hdriver T hpre) m hm hbudget
      (fun s hs ↦ hlocal s (hpre s hs)) T le_rfl
    change ‖x T - y T‖ = R at hT
    have hc := (hb.trans (htime T)).trans_lt hclose
    rw [hT] at hc
    exact lt_irrefl R hc
  intro t
  exact ⟨(reflectedForcing_corridor_prefix hH reflect f g hf hg a b w v x y
    hx hy hd0 hdw hL hΔ hstart ⟨H, hH, le_rfl⟩
    (hdriver _ (fun s _ ↦ (hinside s).le)) m hm hbudget
    (fun s _ ↦ hlocal s (hinside s).le) t t.property.2).trans (htime t), hinside t⟩

end
end MindFormal
