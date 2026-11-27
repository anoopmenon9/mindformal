import MindFormal.Example.PageReductions.ZeroReturnProbability
set_option linter.style.header false

/-! R3's reflection allowance in the source's standard-normal notation. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

def normalCDF (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

theorem gaussian_return_price (h : ℝ≥0) (hh : 0 < h) (c : ℝ) :
    1-2*(gaussianReal 0 h).real (Ici c) = 2*normalCDF (c/Real.sqrt h)-1 := by
  have hh0 : (0:ℝ) < h := hh
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
  have hv : NNReal.mk ((Real.sqrt h)^2) (sq_nonneg _) = h := by
    apply NNReal.coe_injective
    exact Real.sq_sqrt h.coe_nonneg
  have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt h)
  rw [mul_zero,mul_one,hv] at hm
  have ht : (gaussianReal 0 h).real (Ici c) =
      (gaussianReal 0 1).real (Ici (c/Real.sqrt h)) := by
    unfold Measure.real
    rw [← hm,Measure.map_apply (by fun_prop) measurableSet_Ici]
    congr 2
    ext x
    change c ≤ Real.sqrt h*x ↔ c/Real.sqrt h ≤ x
    rw [div_le_iff₀ hs,mul_comm]
  rw [ht]
  let μ := gaussianReal (0:ℝ) 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num)
  have he : μ.real (Ici (c/Real.sqrt h)) = μ.real (Ioi (c/Real.sqrt h)) := by
    apply measureReal_congr
    filter_upwards [show ∀ᵐ x ∂μ, x ≠ c/Real.sqrt h by simp [ae_iff]] with x hx
    exact propext (by change _ ≤ x ↔ _ < x; exact ⟨fun hh ↦ lt_of_le_of_ne hh hx.symm,le_of_lt⟩)
  have hp := probReal_add_probReal_compl (μ := μ) (measurableSet_Iic (a := c/Real.sqrt h))
  rw [compl_Iic] at hp
  change 1-2*μ.real (Ici (c/Real.sqrt h)) = 2*μ.real (Iic (c/Real.sqrt h))-1
  rw [he]
  linarith

end
end MindFormal.PageReductions.Preparation
