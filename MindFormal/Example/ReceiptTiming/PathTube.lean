import MindFormal.Example.ReceiptTiming.NativeTube
import MindFormal.Run.PhysicalRestart
import MindFormal.Run.PhysicalShift

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A stopped-set constant for any actual physical segment. Restriction and
restart may change the entering state and driver; they do not change this
constant or omit any signed state coordinate. -/
theorem path_tube_constant {H δ M : ℝ} (hH : 0 ≤ H) (hδ : 0 < δ)
    (hM : 0 ≤ M) (y : C(HorizonTime H,MindState Content 2 Unit Unit))
    (K₀ : ℝ → Fin 2 → ℝ) (u₀ : ℝ → Content → ℝ)
    (hK₀ : ∀ t ∈ Icc 0 H,‖K₀ t‖ ≤ M)
    (hu₀ : ∀ t ∈ Icc 0 H,‖u₀ t‖ ≤ M) :
    ∃ L : ℝ≥0,∀ (ε γ b : ℝ),0 < ε → ε ≤ 1 → 0 ≤ γ → 0 ≤ b →
      ∀ (K : ℝ → Fin 2 → ℝ) (u q : ℝ → Content → ℝ)
        (start : MindState Content 2 Unit Unit)
        (w x : C(HorizonTime H,MindState Content 2 Unit Unit)),
      PhysicalFixedSolution hH (mind ε).drift (fun t ↦ factoredInput ε (K t) (u t)) q start w x →
      (∀ t ∈ Icc 0 H,‖K t‖ ≤ M) → (∀ t ∈ Icc 0 H,‖u t‖ ≤ M) →
      (∀ t ∈ Icc 0 H,‖q t‖ ≤ 1) →
      (∀ᵐ t : ℝ,∀ _ht : t ∈ Icc 0 H,
        ‖K t-K₀ t‖+‖u t-u₀ t‖ ≤ γ+2*ε^2) →
      ∀ (r₀ : MindState Content 2 Unit Unit)
      (hg : IntervalIntegrable
        (fun t ↦ factoredDrift (0,K₀ t,u₀ t,0,y.IccExtend hH t)) volume 0 H),
      reflectedForcing hH mindFloor _ hg r₀ 0=y →
      y ⟨0,le_rfl,hH⟩=r₀ →
      ‖start-r₀‖ < δ → ‖w‖ ≤ b →
      2*(‖start-r₀‖+H*(L*(ε+γ+2*ε^2))+b)*Real.exp (2*L*H) < δ →
      ∀ t,‖x t-y t‖ < δ := by
  let R := 1+M+‖y‖+δ
  obtain ⟨L,hL⟩ := stopped_coefficient_estimate R
  refine ⟨L,fun ε γ b hε hε1 hγ hb K u q start w x hx hK hu hq hpert r₀ hg hy
    hy0 hstart hw hbudget ↦ ?_⟩
  let f := fun t ↦ assembledDrift (mind ε).drift
    (factoredInput ε (K t) (u t)) (q t) (x.IccExtend hH t)
  let g := fun t ↦ factoredDrift (0,K₀ t,u₀ t,0,y.IccExtend hH t)
  obtain ⟨hf,hxeq⟩ := hx.2.2
  apply closed_joint_tube_ae hH mindFloor f g hf hg start r₀ w 0 x y
    L.coe_nonneg (by positivity : 0 ≤ (L:ℝ)*(ε+γ+2*ε^2)) ?_ hxeq hy ?_ ?_
  · filter_upwards [hpert] with s hs ht hxy
    let t : HorizonTime H := ⟨s,ht⟩
    have hxe : x.IccExtend hH s=x t := Set.IccExtend_val hH x t
    have hye : y.IccExtend hH s=y t := Set.IccExtend_val hH y t
    have hxb : ‖x t‖ ≤ δ+‖y‖ := by
      calc
        ‖x t‖ ≤ ‖x t-y t‖+‖y t‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x t-y t) (y t)
        _ ≤ δ+‖y‖ := add_le_add hxy (y.norm_coe_le_norm t)
    have hz : ‖(ε,K s,u s,q s,x t)‖ ≤ R := by
      apply factoredArguments_bound
      · rw [abs_of_pos hε]; dsimp [R]; linarith [norm_nonneg y]
      · exact (hK s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact (hu s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact (hq s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact hxb.trans (by dsimp [R]; linarith)
    have hz₀ : ‖((0:ℝ),K₀ s,u₀ s,q s,y t)‖ ≤ R := by
      apply factoredArguments_bound
      · dsimp [R]; simp only [abs_zero]; positivity
      · exact (hK₀ s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact (hu₀ s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact (hq s ht).trans (by dsimp [R]; linarith [norm_nonneg y])
      · exact (y.norm_coe_le_norm t).trans (by dsimp [R]; linarith)
    change ‖f s-g s‖ ≤ _
    dsimp only [f,g]
    rw [hxe,hye,factored_actual hε _ _ _ _ (hx.2.1 t)]
    apply (hL ε (K s) (K₀ s) (u s) (u₀ s) (q s) (x t) (y t) hz hz₀).trans
    rw [abs_of_pos hε]
    have hh := mul_le_mul_of_nonneg_left (hs ht) L.coe_nonneg
    nlinarith
  · rw [hx.1,hy0]
    exact hstart
  · simp only [sub_zero]
    calc
      _ ≤ 2*(‖start-r₀‖+H*(L*(ε+γ+2*ε^2))+b)*Real.exp (2*L*H) := by gcongr
      _ < δ := hbudget

end
end MindFormal.ReceiptTiming
