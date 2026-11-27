import MindFormal.Tools.A630MenuSearch.Differentials
set_option linter.style.header false

namespace MindFormal.A630MenuSearch
noncomputable section
open GroupsWorld
open scoped BigOperators
variable {I D V : Type*} [Fintype I] [Fintype D] [Fintype V]
attribute [local instance] Classical.decEq

def coordinateProduct (w x : D → I) : (I → ℝ) → ℝ :=
  productRead (fun d ↦ ContinuousLinearMap.proj (w d))
    (fun d ↦ ContinuousLinearMap.proj (x d))

theorem coordinateProduct_smooth (w x : D → I) : ContDiff ℝ 2 (coordinateProduct w x) :=
  productRead_smooth _ _

theorem coordinateProduct_first (w x : D → I) (s h : I → ℝ) :
    fderiv ℝ (coordinateProduct w x) s h =
      ∑ d, (s (w d)*h (x d)+s (x d)*h (w d)) :=
  productRead_first_apply _ _ _ _

theorem coordinateProduct_second (w x : D → I) (s h k : I → ℝ) :
    secondFDeriv (coordinateProduct w x) s h k =
      ∑ d, (h (w d)*k (x d)+h (x d)*k (w d)) :=
  productRead_second_apply _ _ _ _ _

/-- The full cross-coordinate contraction is derived, before using any
row symmetry or imposing any original-source independence. -/
theorem coordinateProduct_contraction (w x : D → I) (s : I → ℝ) (K : I → I → ℝ) :
    (∑ a, ∑ b, stateSecond (coordinateProduct w x) s a b*K a b) =
      ∑ d, (K (w d) (x d)+K (x d) (w d)) := by
  simp only [stateSecond, coordinateProduct_second, Finset.sum_mul]
  calc
    _ = ∑ a, ∑ d, ∑ b,
        (stateBasis a (w d)*stateBasis b (x d)+
          stateBasis a (x d)*stateBasis b (w d))*K a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b,
        (stateBasis a (w d)*stateBasis b (x d)+
          stateBasis a (x d)*stateBasis b (w d))*K a b := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      simp [stateBasis, Pi.single_apply, add_mul, Finset.sum_add_distrib]

def composedProduct (F : (V → ℝ) → ℝ) (L : (I → ℝ) →L[ℝ] (V → ℝ))
    (w x : D → I) (s : I → ℝ) : ℝ := F (L s)+coordinateProduct w x s

theorem composedProduct_smooth {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (L : (I → ℝ) →L[ℝ] (V → ℝ)) (w x : D → I) :
    ContDiff ℝ 2 (composedProduct F L w x) :=
  (hF.comp L.contDiff).add (coordinateProduct_smooth w x)

theorem composedProduct_first {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (L : (I → ℝ) →L[ℝ] (V → ℝ)) (w x : D → I) (s h : I → ℝ) :
    fderiv ℝ (composedProduct F L w x) s h =
      fderiv ℝ F (L s) (L h)+∑ d, (s (w d)*h (x d)+s (x d)*h (w d)) := by
  change fderiv ℝ (fun y ↦ F (L y)+coordinateProduct w x y) s h = _
  rw [fderiv_fun_add (f := fun y ↦ F (L y))
    ((hF.differentiable (by norm_num) _).comp s L.differentiableAt)
    ((coordinateProduct_smooth w x).differentiable (by norm_num) _)]
  exact congrArg₂ (·+·) (linear_comp_first hF L s h) (coordinateProduct_first w x s h)

theorem composedProduct_second {F : (V → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    (L : (I → ℝ) →L[ℝ] (V → ℝ)) (w x : D → I) (s h k : I → ℝ) :
    secondFDeriv (composedProduct F L w x) s h k =
      secondFDeriv F (L s) (L h) (L k)+
        ∑ d, (h (w d)*k (x d)+h (x d)*k (w d)) := by
  change secondFDeriv (fun y ↦ F (L y)+coordinateProduct w x y) s h k = _
  rw [second_add (F := fun y ↦ F (L y)) (hF.comp L.contDiff) (coordinateProduct_smooth w x),
    linear_comp_second hF, coordinateProduct_second]

end
end MindFormal.A630MenuSearch
