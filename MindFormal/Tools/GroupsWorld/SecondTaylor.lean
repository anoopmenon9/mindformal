import MathFin.Foundations.ItoFormulaAdapted
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
set_option linter.style.header false

/-! A second-order Taylor bound on a real normed state space. C² regularity
supplies both Fréchet derivatives; no derivative-energy premise is assumed. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def secondFDeriv (F : E → ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ F) x

def secondTaylorRemainder (F : E → ℝ) (x y : E) : ℝ :=
  F y - F x - fderiv ℝ F x (y - x) -
    (1 / 2 : ℝ) * secondFDeriv F x (y - x) (y - x)

theorem secondFDeriv_continuous {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (secondFDeriv F) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) F from hF)).2.2
  exact hd.continuous_fderiv (by norm_num)

theorem abs_secondTaylorRemainder_le {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (x y : E) (ε : ℝ)
    (hosc : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖secondFDeriv F (x + s • (y - x)) - secondFDeriv F x‖ ≤ ε) :
    |secondTaylorRemainder F x y| ≤ ε * ‖y - x‖ ^ 2 := by
  let h := y - x
  let p : ℝ → E := fun s ↦ x + s • h
  let g : ℝ → ℝ := fun s ↦ F (p s)
  let g' : ℝ → ℝ := fun s ↦ fderiv ℝ F (p s) h
  let g'' : ℝ → ℝ := fun s ↦ secondFDeriv F (p s) h h
  have hd : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) F from hF)).2.2
  have hp (s : ℝ) : HasDerivAt p h s := by
    simpa only [p, one_smul, id_eq] using ((hasDerivAt_id s).smul_const h).const_add x
  have hg (s : ℝ) : HasDerivAt g (g' s) s :=
    ((hF.differentiable (by norm_num) (p s)).hasFDerivAt).comp_hasDerivAt s (hp s)
  have hg' (s : ℝ) : HasDerivAt g' (g'' s) s := by
    have hdp := ((hd.differentiable (by norm_num) (p s)).hasFDerivAt).comp_hasDerivAt s (hp s)
    simpa only [ContinuousLinearMap.map_zero, add_zero, g', g'', secondFDeriv,
      Function.comp_apply] using
      hdp.clm_apply (hasDerivAt_const s h)
  have hscalar : ∀ s ∈ uIcc (0 : ℝ) 1, |g'' s - g'' 0| ≤ ε * ‖h‖ ^ 2 := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
    have hb : ‖secondFDeriv F (p s) - secondFDeriv F x‖ ≤ ε := hosc s hs'
    change |secondFDeriv F (p s) h h - secondFDeriv F (p 0) h h| ≤ _
    have hp0 : p 0 = x := by simp only [p, zero_smul, add_zero]
    rw [hp0, ← Real.norm_eq_abs]
    change ‖((secondFDeriv F (p s) - secondFDeriv F x) h) h‖ ≤ _
    calc
      _ ≤ ‖(secondFDeriv F (p s) - secondFDeriv F x) h‖ * ‖h‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have ht := MathFin.ItoFormulaAdapted.abs_discreteTaylorRemainder_le_of_abs_sub_le
    hg hg' hscalar
  simpa only [MathFin.discreteTaylorRemainder, g, g', g'', p, h,
    zero_smul, one_smul, add_zero, add_sub_cancel, sub_zero, one_pow,
    mul_one, secondTaylorRemainder] using ht

end
end MindFormal.GroupsWorld
