import MindFormal.Example.PageReductions.QueryMap
import MindFormal.Example.PageReductions.ScalarConvolution
set_option linter.style.header false

/-! The zero-start frozen-G trajectory used only for TR3's path comparison.
It is constructed as a Volterra fixed point, not supplied as a successful run. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ}

theorem convolution_continuous (ν x : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (expConv ν x f) := by
  have hi : Continuous fun t ↦ ∫ r in (0:ℝ)..t, Real.exp (ν*r)*f r :=
    intervalIntegral.continuous_primitive
      (fun _ _ ↦ ((by fun_prop : Continuous fun r ↦ Real.exp (ν*r)*f r)).intervalIntegrable _ _) 0
  unfold expConv
  fun_prop

def volterra (ν : ℝ) (h : ℝ≥0) (F : (Fin N → ℝ) → Fin N → ℝ) (hF : Continuous F)
    (x : C(HorizonTime (h : ℝ), Fin N → ℝ)) : C(HorizonTime (h:ℝ), Fin N → ℝ) where
  toFun t i := expConv ν 0 (fun r ↦ F (x.IccExtend h.coe_nonneg r) i) t
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact (convolution_continuous ν 0
      ((continuous_apply i).comp (hF.comp (x.IccExtend h.coe_nonneg).continuous))).comp
        continuous_subtype_val

theorem volterra_contract {ν L : ℝ} (hν : 0 < ν) (hL0 : 0 ≤ L) (hL : L < 1)
    (h : ℝ≥0) (F : (Fin N → ℝ) → Fin N → ℝ) (hF : Continuous F)
    (hlip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ContractingWith ⟨L,hL0⟩ (volterra ν h F hF) := by
  refine ⟨hL,LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [dist_eq_norm]
  change ‖volterra ν h F hF x-volterra ν h F hF y‖ ≤ L*‖x-y‖
  apply (ContinuousMap.norm_le _ (mul_nonneg hL0 (norm_nonneg _))).mpr
  intro t
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL0 (norm_nonneg _))).mpr
  intro i
  change |expConv ν 0 (fun r ↦ F (x.IccExtend h.coe_nonneg r) i) t-
    expConv ν 0 (fun r ↦ F (y.IccExtend h.coe_nonneg r) i) t| ≤ _
  apply convolution_uniform_le hν t.property.1 (mul_nonneg hL0 (norm_nonneg _))
    (((continuous_apply i).comp (hF.comp (x.IccExtend
      h.coe_nonneg).continuous)).intervalIntegrable _ _)
    (((continuous_apply i).comp (hF.comp (y.IccExtend
      h.coe_nonneg).continuous)).intervalIntegrable _ _)
  apply Filter.Eventually.of_forall
  intro r _
  have he := norm_le_pi_norm (F (x.IccExtend h.coe_nonneg r)-F (y.IccExtend h.coe_nonneg r)) i
  have ht := hlip (x.IccExtend h.coe_nonneg r) (y.IccExtend h.coe_nonneg r)
  have hp : ‖x.IccExtend h.coe_nonneg r-y.IccExtend h.coe_nonneg r‖ ≤ ‖x-y‖ :=
    (x-y).norm_coe_le_norm (Set.projIcc 0 (h:ℝ) h.coe_nonneg r)
  simpa only [Pi.sub_apply,Real.norm_eq_abs,Function.comp_def] using
    he.trans (ht.trans (mul_le_mul_of_nonneg_left hp hL0))

/-- Every finite query horizon has its unique comparison path from zero.
The entire field, including clipping, self links and all competitors, is retained. -/
theorem frozen_trajectory {ν σ g M : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hg : 0 < g) (hg1 : g < 1) (hM : 0 ≤ M) (h : ℝ≥0)
    (G : Fin N → Fin N → ℝ) (p : Fin N) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N σ M < 1) :
    ∃ x : C(ℝ, Fin N → ℝ),
      (∀ t ∈ Icc (0:ℝ) h, ∀ i,
        x t i = expConv ν 0 (fun r ↦ field σ g G p (x r) i) t) ∧
      (∀ t ∈ Icc (0:ℝ) h, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1-g) ∧ x 0 = 0 := by
  have hL0 : 0 ≤ rate N σ M := by unfold rate; positivity
  have hF := (contract hσ hM g G p hrow hL).2.continuous
  have hc := volterra_contract hν hL0 hL h (field σ g G p) hF
    (field_lipschitz hσ hM g G p hrow)
  let y := hc.fixedPoint (volterra ν h (field σ g G p) hF)
  have hy : volterra ν h (field σ g G p) hF y = y := hc.fixedPoint_isFixedPt
  let x := y.IccExtend h.coe_nonneg
  have hx : ∀ t ∈ Icc (0:ℝ) h, ∀ i,
      x t i = expConv ν 0 (fun r ↦ field σ g G p (x r) i) t := by
    intro t ht i
    have he := congrArg (fun z : C(HorizonTime (h:ℝ), Fin N → ℝ) ↦ z ⟨t,ht⟩ i) hy
    change expConv ν 0 (fun r ↦ field σ g G p (x r) i) t = y ⟨t,ht⟩ i at he
    rw [he]
    exact congrFun (Set.IccExtend_val h.coe_nonneg y ⟨t,ht⟩) i
  refine ⟨x,hx,?_,?_⟩
  · intro t ht i
    rw [hx t ht i]
    have hi := expConv_bounds hν ht.1 le_rfl
      (((continuous_apply i).comp (hF.comp x.continuous)).intervalIntegrable 0 t)
      (fun r _ ↦ (field_bounds hσ hg hg1 G p (x r) i).1)
      (fun r _ ↦ (field_bounds hσ hg hg1 G p (x r) i).2)
    simpa only [max_eq_right (by linarith : (0:ℝ) ≤ 1-g),Function.comp_def] using hi
  · ext i
    rw [hx 0 ⟨le_rfl,h.coe_nonneg⟩ i,expConv_zero]
    rfl

end
end MindFormal.PageReductions.Query
