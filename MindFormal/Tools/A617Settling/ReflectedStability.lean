import MindFormal.Tools.PathwiseContinuation
set_option linter.style.header false

/-! Finite-horizon sensitivity of the original zero-floor equation.
The discrepancy is an integrated forcing error; switching times need
not agree pointwise. No modified physical equation is constructed. -/
namespace MindFormal.A617Settling
noncomputable section
open Set MeasureTheory
open scoped Topology

theorem reflectedForcing_stability {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (reflect : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (s z : I → ℝ) (w v x y : C(HorizonTime H, I → ℝ))
    (hx : reflectedForcing hH reflect f hf s w = x)
    (hy : reflectedForcing hH reflect g hg z v = y)
    {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hd : ∀ t : HorizonTime H,
      ‖(∫ r in (0 : ℝ)..(t : ℝ), f r) - (∫ r in (0 : ℝ)..(t : ℝ), g r)‖ ≤
        D + L * ∫ r in (0 : ℝ)..(t : ℝ),
          ‖x.IccExtend hH r - y.IccExtend hH r‖) :
    ∀ t : HorizonTime H, ‖x t - y t‖ ≤
      2 * (‖s-z‖ + ‖w-v‖ + D) * Real.exp (2 * L * H) := by
  let E := runningPathNorm (x-y)
  let B : ℝ → ℝ := E.IccExtend hH
  have hBc : Continuous B := (E.IccExtend hH).continuous
  have hBe (t : HorizonTime H) : B t = E t := Set.IccExtend_val hH E t
  have hBn (r : ℝ) (hr : r ∈ Icc 0 H) : 0 ≤ B r := by
    rw [show B r = E ⟨r,hr⟩ from hBe ⟨r,hr⟩]
    exact (runningPathNorm_ge (x-y) _ _ le_rfl).1
  have hXB (r : ℝ) (hr : r ∈ Icc 0 H) :
      ‖x.IccExtend hH r-y.IccExtend hH r‖ ≤ B r := by
    change ‖Set.IccExtend hH x r-Set.IccExtend hH y r‖ ≤ B r
    rw [Set.IccExtend_val hH x ⟨r,hr⟩,Set.IccExtend_val hH y ⟨r,hr⟩,hBe ⟨r,hr⟩]
    exact (runningPathNorm_ge (x-y) _ _ le_rfl).2
  have hE (t : HorizonTime H) :
      E t ≤ 2 * (‖s-z‖+‖w-v‖+D) + 2 * L * ∫ r in (0 : ℝ)..(t : ℝ), B r := by
    have hIB : 0 ≤ ∫ r in (0 : ℝ)..(t : ℝ), B r :=
      intervalIntegral.integral_nonneg t.property.1
        (fun r hr ↦ hBn r ⟨hr.1,hr.2.trans t.property.2⟩)
    let C := ‖s-z‖+‖w-v‖+D+L*∫ r in (0 : ℝ)..(t : ℝ), B r
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hfree (a : HorizonTime H) (ha : a ≤ t) :
        ‖forcingInput hH f hf s w a-forcingInput hH g hg z v a‖ ≤ C := by
      have hIA : (∫ r in (0 : ℝ)..(a : ℝ),
          ‖x.IccExtend hH r-y.IccExtend hH r‖) ≤
            ∫ r in (0 : ℝ)..(a : ℝ), B r := by
        apply intervalIntegral.integral_mono_on a.property.1
          (((x.IccExtend hH).continuous.sub
            (y.IccExtend hH).continuous).norm.intervalIntegrable _ _)
          (hBc.intervalIntegrable _ _)
        intro r hr
        exact hXB r ⟨hr.1,hr.2.trans a.property.2⟩
      have hIAT : (∫ r in (0 : ℝ)..(a : ℝ), B r) ≤
          ∫ r in (0 : ℝ)..(t : ℝ), B r := by
        apply intervalIntegral.integral_mono_interval le_rfl a.property.1 ha
          ?_ (hBc.intervalIntegrable _ _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact hBn r ⟨hr.1.le,hr.2.trans t.property.2⟩
      have he : forcingInput hH f hf s w a-forcingInput hH g hg z v a =
          (s-z)+((∫ r in (0 : ℝ)..(a : ℝ),f r)-(∫ r in (0 : ℝ)..(a : ℝ),g r))+
            (w-v) a := by
        change (s+(∫ r in (0 : ℝ)..(a : ℝ),f r)+w a)-
          (z+(∫ r in (0 : ℝ)..(a : ℝ),g r)+v a) =
          (s-z)+((∫ r in (0 : ℝ)..(a : ℝ),f r)-
            (∫ r in (0 : ℝ)..(a : ℝ),g r))+(w a-v a)
        abel
      rw [he]
      calc
        _ ≤ ‖s-z‖ + ‖(∫ r in (0 : ℝ)..(a : ℝ),f r)-
            (∫ r in (0 : ℝ)..(a : ℝ),g r)‖ + ‖(w-v) a‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ C := by
          have hi := (hd a).trans (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (hIA.trans hIAT) hL))
          have hw := (w-v).norm_coe_le_norm a
          change ‖w a-v a‖ ≤ ‖w-v‖ at hw
          dsimp [C]
          linarith
    have he : E t ≤ 2*C := by
      apply runningPathNorm_le (x-y) t (by positivity)
      intro a ha
      have hb := productReflection_error reflect (forcingInput hH f hf s w)
        (forcingInput hH g hg z v) a hC (fun r hr ↦ hfree r (hr.trans ha))
      change ‖reflectedForcing hH reflect f hf s w a-
        reflectedForcing hH reflect g hg z v a‖ ≤ _ at hb
      simpa only [hx,hy,ContinuousMap.sub_apply] using hb
    dsimp [C] at he
    linarith
  have hG := pathwise_integral_gronwall (H := H)
    (show 0 ≤ 2*(‖s-z‖+‖w-v‖+D) by positivity)
    (show 0 ≤ 2*L by positivity) B hBc hBn (by
      intro t ht
      simpa only [hBe ⟨t,ht⟩] using hE ⟨t,ht⟩)
  intro t
  have hb := hG t t.property
  rw [hBe] at hb
  apply ((runningPathNorm_ge (x-y) t t le_rfl).2.trans hb).trans
  gcongr
  exact t.property.2

end
end MindFormal.A617Settling
