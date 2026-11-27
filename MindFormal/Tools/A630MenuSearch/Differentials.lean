import MindFormal.Tools.A630MenuSearch.Products
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open GroupsWorld
open scoped BigOperators
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem linear_comp_first {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (L : E →L[ℝ] V) (x h : E) :
    fderiv ℝ (fun y ↦ F (L y)) x h = fderiv ℝ F (L x) (L h) := by
  change fderiv ℝ (F ∘ L) x h = _
  rw [fderiv_comp x (hF.differentiable (by norm_num) _) L.differentiableAt]
  simp only [L.fderiv, ContinuousLinearMap.comp_apply]

theorem linear_comp_second {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (L : E →L[ℝ] V) (x h k : E) :
    secondFDeriv (fun y ↦ F (L y)) x h k = secondFDeriv F (L x) (L h) (L k) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1+1) F from hF)).2.2
  have he y : fderiv ℝ (fun z ↦ F (L z)) y = (fderiv ℝ F (L y)).comp L := by
    change fderiv ℝ (F ∘ L) y = _
    rw [fderiv_comp y (hF.differentiable (by norm_num) _) L.differentiableAt]
    simp only [L.fderiv]
  change (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ F (L z)) y) x) h k = _
  simp_rw [he]
  have hc := fderiv_clm_comp
    (((hd.differentiable (by norm_num)) (L x)).comp x L.differentiableAt)
    (differentiableAt_const (x := x) L)
  change fderiv ℝ (fun y ↦ (fderiv ℝ F (L y)).comp L) x = _ at hc
  rw [hc]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  change (fderiv ℝ ((fderiv ℝ F) ∘ L) x h) (L k) = _
  rw [fderiv_comp x (hd.differentiable (by norm_num) _) L.differentiableAt]
  simp only [L.fderiv, ContinuousLinearMap.comp_apply]
  rfl

theorem second_add {F G : E → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (x h k : E) : secondFDeriv (fun y ↦ F y+G y) x h k =
      secondFDeriv F x h k+secondFDeriv G x h k := by
  have hdF : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1+1) F from hF)).2.2
  have hdG : ContDiff ℝ 1 (fderiv ℝ G) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1+1) G from hG)).2.2
  change (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ F z+G z) y) x) h k = _
  simp_rw [fderiv_fun_add (hF.differentiable (by norm_num) _)
    (hG.differentiable (by norm_num) _)]
  rw [fderiv_fun_add (hdF.differentiable (by norm_num) _) (hdG.differentiable (by norm_num) _)]
  rfl

end
end MindFormal.A630MenuSearch
